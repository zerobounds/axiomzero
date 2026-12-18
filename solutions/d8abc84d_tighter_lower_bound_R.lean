-- Prove2Me Theorem: ReversibleCA.tighter_lower_bound_R
-- URL: https://prove2.me/theorems/d8abc84d-ad3d-4c99-8635-88d7e6158fdb

import Lean

namespace ReversibleCA

def Coord : Type := Int × Int
def Config : Type := Coord → Bool
def Bijective {α β : Type} (f : α → β) : Prop := (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)
def Nbhd : Type := Fin 3 × Fin 3
deriving BEq, DecidableEq
def LocalRule : Type := (Nbhd → Bool) → Bool
def globalMap (f : LocalRule) (c : Config) : Config :=
  fun z => f (fun ⟨i, j⟩ => c (z.1 + (i.val - 1 : Int), z.2 + (j.val - 1 : Int)))
def IsReversible (f : LocalRule) : Prop := Bijective (globalMap f)

namespace ReversibleCAProof

/-! ## 1. Primitive Helpers and Geometry of the 3×3 Moore Neighborhood -/

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
theorem nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
theorem nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

theorem nat_beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro hf heq; rw [heq, Nat.beq_refl] at hf; exact Bool.noConfusion hf
  · intro hne; cases h : Nat.beq a b
    · rfl
    · exact False.elim (hne (Nat.eq_of_beq_eq_true h))

noncomputable def boolEq (a b : Bool) : Bool :=
  match a, b with
  | true, true => true
  | false, false => true
  | _, _ => false

theorem boolEq_iff (a b : Bool) : boolEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp only [boolEq] <;> decide

theorem fin8_ind {P : Fin 8 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩)
    (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩) :
    ∀ k : Fin 8, P k := by
  intro ⟨v, hv⟩
  cases v with
  | zero => exact h0
  | succ v => cases v with
    | zero => exact h1
    | succ v => cases v with
      | zero => exact h2
      | succ v => cases v with
        | zero => exact h3
        | succ v => cases v with
          | zero => exact h4
          | succ v => cases v with
            | zero => exact h5
            | succ v => cases v with
              | zero => exact h6
              | succ v => cases v with
                | zero => exact h7
                | succ v => exact False.elim (by omega)

noncomputable def center : Nbhd := (⟨1, by decide⟩, ⟨1, by decide⟩)

noncomputable def dirCell : Fin 8 → Nbhd
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨3, _⟩ => (⟨1, by decide⟩, ⟨0, by decide⟩)
  | ⟨4, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨5, _⟩ => (⟨2, by decide⟩, ⟨0, by decide⟩)
  | ⟨6, _⟩ => (⟨2, by decide⟩, ⟨1, by decide⟩)
  | ⟨7, _⟩ => (⟨2, by decide⟩, ⟨2, by decide⟩)

noncomputable def offsetOf (nb : Nbhd) : Coord := ((nb.1.val : Int) - 1, (nb.2.val : Int) - 1)
noncomputable def dirOff (k : Fin 8) : Coord := offsetOf (dirCell k)
noncomputable def addCoord (z w : Coord) : Coord := (z.1 + w.1, z.2 + w.2)
noncomputable def negDir (k : Fin 8) : Fin 8 := ⟨7 - k.val, by omega⟩

theorem addCoord_dirOff_negDir (z : Coord) (k : Fin 8) :
    addCoord (addCoord z (dirOff k)) (dirOff (negDir k)) = z := by
  rcases z with ⟨x, y⟩
  revert k
  apply fin8_ind <;> (simp [addCoord, dirOff, offsetOf, dirCell, negDir]; apply Prod.ext <;> omega)

noncomputable def packBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * packBits bs

theorem packBits_lt (bs : List Bool) : packBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp only [packBits, List.length_nil, Nat.pow_zero]; omega
  | cons b bs ih =>
    simp only [packBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem testBit_packBits_zero (b : Bool) (bs : List Bool) :
    (packBits (b :: bs)).testBit 0 = b := by
  cases b <;> simp only [packBits, Bool.false_eq_true, ↓reduceIte, Nat.testBit_zero]
  · have h : (0 + 2 * packBits bs) % 2 = 0 := by omega
    rw [h]; rfl
  · have h : (1 + 2 * packBits bs) % 2 = 1 := by omega
    rw [h]; rfl

theorem testBit_packBits_succ (b : Bool) (bs : List Bool) (k : Nat) :
    (packBits (b :: bs)).testBit (k + 1) = (packBits bs).testBit k := by
  have h1 : (if b then 1 else 0) + 2 * packBits bs = 2 * packBits bs + (if b then 1 else 0) := by omega
  rw [packBits, h1]
  have hdiv : (2 * packBits bs + (if b then 1 else 0)) / 2 = packBits bs := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [Nat.testBit_succ, hdiv]

noncomputable def encodeNbhd (nb : Nbhd → Bool) : Nat :=
  packBits [
    nb (dirCell ⟨0, by decide⟩),
    nb (dirCell ⟨1, by decide⟩),
    nb (dirCell ⟨2, by decide⟩),
    nb (dirCell ⟨3, by decide⟩),
    nb (dirCell ⟨4, by decide⟩),
    nb (dirCell ⟨5, by decide⟩),
    nb (dirCell ⟨6, by decide⟩),
    nb (dirCell ⟨7, by decide⟩)
  ]

theorem encodeNbhd_lt (nb : Nbhd → Bool) : encodeNbhd nb < 256 := by
  simpa [encodeNbhd] using packBits_lt [
    nb (dirCell ⟨0, by decide⟩), nb (dirCell ⟨1, by decide⟩),
    nb (dirCell ⟨2, by decide⟩), nb (dirCell ⟨3, by decide⟩),
    nb (dirCell ⟨4, by decide⟩), nb (dirCell ⟨5, by decide⟩),
    nb (dirCell ⟨6, by decide⟩), nb (dirCell ⟨7, by decide⟩)
  ]

theorem testBit_encodeNbhd (nb : Nbhd → Bool) (k : Fin 8) :
    (encodeNbhd nb).testBit k.val = nb (dirCell k) := by
  revert k
  apply fin8_ind
  · simp only [encodeNbhd, testBit_packBits_zero]
  · simp only [encodeNbhd, testBit_packBits_succ, testBit_packBits_zero]
  · simp only [encodeNbhd, testBit_packBits_succ, testBit_packBits_zero]
  · simp only [encodeNbhd, testBit_packBits_succ, testBit_packBits_zero]
  · simp only [encodeNbhd, testBit_packBits_succ, testBit_packBits_zero]
  · simp only [encodeNbhd, testBit_packBits_succ, testBit_packBits_zero]
  · simp only [encodeNbhd, testBit_packBits_succ, testBit_packBits_zero]
  · simp only [encodeNbhd, testBit_packBits_succ, testBit_packBits_zero]

noncomputable def decodeNbhd (p : Nat) (b : Bool) : Nbhd → Bool
  | (⟨0, _⟩, ⟨0, _⟩) => p.testBit 0
  | (⟨0, _⟩, ⟨1, _⟩) => p.testBit 1
  | (⟨0, _⟩, ⟨2, _⟩) => p.testBit 2
  | (⟨1, _⟩, ⟨0, _⟩) => p.testBit 3
  | (⟨1, _⟩, ⟨1, _⟩) => b
  | (⟨1, _⟩, ⟨2, _⟩) => p.testBit 4
  | (⟨2, _⟩, ⟨0, _⟩) => p.testBit 5
  | (⟨2, _⟩, ⟨1, _⟩) => p.testBit 6
  | (⟨2, _⟩, ⟨2, _⟩) => p.testBit 7

theorem decodeNbhd_center (p : Nat) (b : Bool) : decodeNbhd p b center = b := rfl

theorem decodeNbhd_dirCell (p : Nat) (b : Bool) (k : Fin 8) :
    decodeNbhd p b (dirCell k) = p.testBit k.val := by
  revert k
  apply fin8_ind <;> rfl

theorem encodeNbhd_decodeNbhd (p : Nat) (hp : p < 256) (b : Bool) :
    encodeNbhd (decodeNbhd p b) = p := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [testBit_encodeNbhd (decodeNbhd p b) ⟨i, hi⟩, decodeNbhd_dirCell]
  · have h2 : 256 ≤ 2 ^ i := by
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encodeNbhd_lt _) h2),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp h2)]

/-! ## 2. Toggle Rules and Unified One-Way Triangular Reversibility Theorem -/

noncomputable def nbhdAt (c : Config) (z : Coord) : Nbhd → Bool :=
  fun ⟨i, j⟩ => c (z.1 + ((i.val : Int) - 1), z.2 + ((j.val : Int) - 1))

noncomputable def patAt (c : Config) (z : Coord) : Nat := encodeNbhd (nbhdAt c z)

theorem testBit_patAt (c : Config) (z : Coord) (k : Fin 8) :
    (patAt c z).testBit k.val = c (addCoord z (dirOff k)) := by
  rw [patAt, testBit_encodeNbhd]
  rfl

noncomputable def mkRule (neg : Bool) (pred : Nat → Bool) : LocalRule :=
  fun nb => xor (xor (nb center) neg) (pred (encodeNbhd nb))

theorem nbhdAt_center (c : Config) (z : Coord) : nbhdAt c z center = c z := by
  rcases z with ⟨x, y⟩
  simp [nbhdAt, center]

theorem globalMap_mkRule_false (pred : Nat → Bool) (c : Config) (z : Coord) :
    globalMap (mkRule false pred) c z = xor (c z) (pred (patAt c z)) := by
  simp only [globalMap, mkRule, Bool.xor_false]
  change xor (nbhdAt c z center) (pred (patAt c z)) = xor (c z) (pred (patAt c z))
  rw [nbhdAt_center]

theorem globalMap_mkRule_true (pred : Nat → Bool) (c : Config) (z : Coord) :
    globalMap (mkRule true pred) c z = !(globalMap (mkRule false pred) c z) := by
  simp only [globalMap, mkRule]
  change xor (xor (nbhdAt c z center) true) (pred (patAt c z)) =
         !(xor (xor (nbhdAt c z center) false) (pred (patAt c z)))
  rw [nbhdAt_center]
  cases c z <;> cases pred (patAt c z) <;> rfl

theorem bijective_of_inverses {α β : Type} (f : α → β) (g : β → α)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) : Bijective f :=
  ⟨fun x y h => by rw [← hgf x, ← hgf y, h], fun y => ⟨g y, hfg y⟩⟩

theorem isReversible_neg (pred : Nat → Bool) (h : IsReversible (mkRule false pred)) :
    IsReversible (mkRule true pred) := by
  rcases h with ⟨hinj, hsurj⟩
  constructor
  · intro x y hxy
    apply hinj
    funext z
    have hz := congrFun hxy z
    rw [globalMap_mkRule_true, globalMap_mkRule_true] at hz
    cases h1 : globalMap (mkRule false pred) x z <;>
    cases h2 : globalMap (mkRule false pred) y z <;>
    rw [h1, h2] at hz <;> first | rfl | exact Bool.noConfusion hz
  · intro y
    rcases hsurj (fun z => !(y z)) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    funext z
    rw [globalMap_mkRule_true, congrFun hx z, Bool.not_not]

theorem mkRule_injective {neg1 neg2 : Bool} {p1 p2 : Nat → Bool}
    (h01 : p1 0 = false) (h02 : p2 0 = false)
    (heq : mkRule neg1 p1 = mkRule neg2 p2) :
    neg1 = neg2 ∧ ∀ p < 256, p1 p = p2 p := by
  have hneg : neg1 = neg2 := by
    have h0 := congrFun heq (decodeNbhd 0 false)
    simp only [mkRule, decodeNbhd_center, encodeNbhd_decodeNbhd 0 (by decide) false,
      h01, h02, Bool.false_xor, Bool.xor_false] at h0
    exact h0
  refine ⟨hneg, ?_⟩
  intro p hp
  have hpeq := congrFun heq (decodeNbhd p false)
  simp only [mkRule, decodeNbhd_center, encodeNbhd_decodeNbhd p hp false,
    Bool.false_xor, hneg] at hpeq
  cases neg2 <;> cases h1 : p1 p <;> cases h2 : p2 p <;>
    rw [h1, h2] at hpeq <;> first | rfl | exact Bool.noConfusion hpeq

abbrev Cube := Nat × Nat

noncomputable def matchesCube (cu : Cube) (p : Nat) : Bool := (p &&& cu.1) == cu.2

noncomputable def inCubes (cs : List Cube) (p : Nat) : Bool := cs.any (fun cu => matchesCube cu p)

theorem inCubes_eq_true (cs : List Cube) (p : Nat) :
    inCubes cs p = true ↔ ∃ cu ∈ cs, matchesCube cu p = true := by
  simp only [inCubes, List.any_eq_true]

theorem matchesCube_bit (cu : Cube) (p : Nat) (k : Nat)
    (hm : matchesCube cu p = true) (hk : cu.1.testBit k = true) :
    p.testBit k = cu.2.testBit k := by
  have heq : (p &&& cu.1) = cu.2 := by
    simpa only [matchesCube, beq_iff_eq] using hm
  have hb := congrArg (fun n => n.testBit k) heq
  rw [Nat.testBit_and, hk, Bool.and_true] at hb
  exact hb

theorem matchesCube_of_agree (cu : Cube) (p q : Nat) (hmask : cu.1 < 256)
    (hagree : ∀ k : Fin 8, cu.1.testBit k.val = true → p.testBit k.val = q.testBit k.val) :
    matchesCube cu p = matchesCube cu q := by
  have hand : (p &&& cu.1) = (q &&& cu.1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hi : i < 8
    · cases hbi : cu.1.testBit i
      · simp only [Bool.and_false]
      · simp only [Bool.and_true, hagree ⟨i, hi⟩ hbi]
    · have h2 : 256 ≤ 2 ^ i := by
        calc 256 = 2 ^ 8 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmask h2), Bool.and_false, Bool.and_false]
  simp only [matchesCube, hand]

def Blocks (cA cB : Cube) (u : Fin 8) (eMask : Nat) : Prop :=
  ∃ (e eu : Fin 8),
    eMask.testBit e.val = true ∧
    cA.1.testBit e.val = true ∧
    cB.1.testBit eu.val = true ∧
    (∀ z : Coord, addCoord (addCoord z (dirOff u)) (dirOff e) = addCoord z (dirOff eu)) ∧
    cA.2.testBit e.val ≠ cB.2.testBit eu.val

theorem blocks_contradiction {cA cB : Cube} {u : Fin 8} {eMask : Nat} {c : Config} {z : Coord}
    (hb : Blocks cA cB u eMask)
    (hA : matchesCube cA (patAt c (addCoord z (dirOff u))) = true)
    (hB : matchesCube cB (patAt c z) = true) : False := by
  rcases hb with ⟨e, eu, _, hAe, hBeu, hgeom, hne⟩
  have h1 := matchesCube_bit cA (patAt c (addCoord z (dirOff u))) e.val hA hAe
  have h2 := matchesCube_bit cB (patAt c z) eu.val hB hBeu
  rw [testBit_patAt, hgeom z] at h1
  rw [testBit_patAt] at h2
  exact hne (h1.symm.trans h2)

theorem involution_of_selfBlocking (C : List Cube)
    (hmask : ∀ cu ∈ C, cu.1 < 256)
    (hblock : ∀ cA ∈ C, ∀ cB ∈ C, ∀ u : Fin 8, cB.1.testBit u.val = true → Blocks cA cB u 255) :
    ∀ c z, inCubes C (patAt (globalMap (mkRule false (inCubes C)) c) z) = inCubes C (patAt c z) := by
  have noCare : ∀ c z cB, cB ∈ C → matchesCube cB (patAt c z) = true →
      ∀ u : Fin 8, cB.1.testBit u.val = true → inCubes C (patAt c (addCoord z (dirOff u))) = false := by
    intro c z cB hcB hmB u hu
    cases h : inCubes C (patAt c (addCoord z (dirOff u)))
    · rfl
    · rw [inCubes_eq_true] at h
      rcases h with ⟨cA, hcA, hmA⟩
      exact False.elim (blocks_contradiction (hblock cA hcA cB hcB u hu) hmA hmB)
  have hfwd : ∀ c z, inCubes C (patAt c z) = true →
      inCubes C (patAt (globalMap (mkRule false (inCubes C)) c) z) = true := by
    intro c z h
    rw [inCubes_eq_true] at h ⊢
    rcases h with ⟨cB, hcB, hmB⟩
    refine ⟨cB, hcB, ?_⟩
    rw [← hmB]
    apply matchesCube_of_agree cB _ _ (hmask cB hcB)
    intro u hu
    rw [testBit_patAt, testBit_patAt, globalMap_mkRule_false, noCare c z cB hcB hmB u hu, Bool.xor_false]
  intro c z
  cases h : inCubes C (patAt c z)
  · cases h' : inCubes C (patAt (globalMap (mkRule false (inCubes C)) c) z)
    · rfl
    · rw [inCubes_eq_true] at h'
      rcases h' with ⟨cB, hcB, hmB'⟩
      have hcare : ∀ u : Fin 8, cB.1.testBit u.val = true →
          inCubes C (patAt c (addCoord z (dirOff u))) = false := by
        intro u hu
        cases hw : inCubes C (patAt c (addCoord z (dirOff u)))
        · rfl
        · rw [inCubes_eq_true] at hw
          rcases hw with ⟨cA, hcA, hmA⟩
          rcases hblock cA hcA cB hcB u hu with ⟨e, eu, _, hAe, hBeu, hgeom, hne⟩
          have h1 := matchesCube_bit cA (patAt c (addCoord z (dirOff u))) e.val hmA hAe
          have h2 := matchesCube_bit cB (patAt (globalMap (mkRule false (inCubes C)) c) z) eu.val hmB' hBeu
          rw [testBit_patAt] at h1 h2
          have hyNoFlip : inCubes C (patAt c (addCoord (addCoord z (dirOff u)) (dirOff e))) = false :=
            noCare c (addCoord z (dirOff u)) cA hcA hmA e hAe
          have hyEq : globalMap (mkRule false (inCubes C)) c (addCoord z (dirOff eu)) =
              c (addCoord z (dirOff eu)) := by
            rw [← hgeom z, globalMap_mkRule_false, hyNoFlip, Bool.xor_false]
          rw [hyEq, ← hgeom z] at h2
          exact False.elim (hne (h1.symm.trans h2))
      have hmB : matchesCube cB (patAt c z) = true := by
        rw [← hmB']
        apply matchesCube_of_agree cB _ _ (hmask cB hcB)
        intro u hu
        rw [testBit_patAt, testBit_patAt, globalMap_mkRule_false, hcare u hu, Bool.xor_false]
      have htrue : inCubes C (patAt c z) = true := (inCubes_eq_true C _).mpr ⟨cB, hcB, hmB⟩
      rw [h] at htrue
      exact Bool.noConfusion htrue
  · exact hfwd c z h

theorem globalMap_involution (C : List Cube)
    (hmask : ∀ cu ∈ C, cu.1 < 256)
    (hblock : ∀ cA ∈ C, ∀ cB ∈ C, ∀ u : Fin 8, cB.1.testBit u.val = true → Blocks cA cB u 255)
    (c : Config) :
    globalMap (mkRule false (inCubes C)) (globalMap (mkRule false (inCubes C)) c) = c := by
  funext z
  rw [globalMap_mkRule_false, involution_of_selfBlocking C hmask hblock,
      globalMap_mkRule_false]
  cases c z <;> cases inCubes C (patAt c z) <;> rfl

theorem oneWay_triangular_reversible (C1 C2 : List Cube) (m1 : Nat)
    (hm1_lt : m1 < 256)
    (hm1_sym : ∀ k : Fin 8, m1.testBit (negDir k).val = m1.testBit k.val)
    (hC1_mask : ∀ cu ∈ C1, cu.1 = m1)
    (hC2_mask : ∀ cu ∈ C2, cu.1 < 256)
    (hdisj : ∀ c1 ∈ C1, ∀ c2 ∈ C2, ∀ p : Nat, matchesCube c1 p = true → matchesCube c2 p = false)
    (hB1 : ∀ cA ∈ C1, ∀ cB ∈ C1, ∀ u : Fin 8, cB.1.testBit u.val = true → Blocks cA cB u 255)
    (hB2 : ∀ cA ∈ C2, ∀ cB ∈ C2, ∀ u : Fin 8, cB.1.testBit u.val = true → Blocks cA cB u 255)
    (hOW : ∀ cA ∈ C2, ∀ cB ∈ C1, ∀ u : Fin 8, cB.1.testBit u.val = true → Blocks cA cB u m1) :
    IsReversible (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) := by
  have hC1_lt : ∀ cu ∈ C1, cu.1 < 256 := fun cu h => (hC1_mask cu h) ▸ hm1_lt
  have hSdisj : ∀ p, inCubes C1 p = true → inCubes C2 p = false := by
    intro p h1
    rw [inCubes_eq_true] at h1
    rcases h1 with ⟨c1, hc1, hm1⟩
    cases h2 : inCubes C2 p
    · rfl
    · rw [inCubes_eq_true] at h2
      rcases h2 with ⟨c2, hc2, hm2⟩
      have hf := hdisj c1 hc1 c2 hc2 p hm1
      rw [hm2] at hf
      exact Bool.noConfusion hf
  have noCare1 : ∀ c z cB, cB ∈ C1 → matchesCube cB (patAt c z) = true →
      ∀ u : Fin 8, cB.1.testBit u.val = true →
      (inCubes C1 (patAt c (addCoord z (dirOff u))) || inCubes C2 (patAt c (addCoord z (dirOff u)))) = false := by
    intro c z cB hcB hmB u hu
    cases h : (inCubes C1 (patAt c (addCoord z (dirOff u))) || inCubes C2 (patAt c (addCoord z (dirOff u))))
    · rfl
    · rw [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rw [inCubes_eq_true] at h1
        rcases h1 with ⟨cA, hcA, hmA⟩
        exact False.elim (blocks_contradiction (hB1 cA hcA cB hcB u hu) hmA hmB)
      · rw [inCubes_eq_true] at h2
        rcases h2 with ⟨cA, hcA, hmA⟩
        exact False.elim (blocks_contradiction (hOW cA hcA cB hcB u hu) hmA hmB)
  have noCare2 : ∀ c z cB, cB ∈ C2 → matchesCube cB (patAt c z) = true →
      ∀ u : Fin 8, cB.1.testBit u.val = true → inCubes C2 (patAt c (addCoord z (dirOff u))) = false := by
    intro c z cB hcB hmB u hu
    cases h : inCubes C2 (patAt c (addCoord z (dirOff u)))
    · rfl
    · rw [inCubes_eq_true] at h
      rcases h with ⟨cA, hcA, hmA⟩
      exact False.elim (blocks_contradiction (hB2 cA hcA cB hcB u hu) hmA hmB)
  have hF_pres_S1 : ∀ c z,
      inCubes C1 (patAt (globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) c) z) =
      inCubes C1 (patAt c z) := by
    intro c z
    cases h : inCubes C1 (patAt c z)
    · cases h' : inCubes C1 (patAt (globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) c) z)
      · rfl
      · rw [inCubes_eq_true] at h'
        rcases h' with ⟨cB, hcB, hmB'⟩
        have hcare : ∀ u : Fin 8, cB.1.testBit u.val = true →
            (inCubes C1 (patAt c (addCoord z (dirOff u))) || inCubes C2 (patAt c (addCoord z (dirOff u)))) = false := by
          intro u hu
          cases hw : (inCubes C1 (patAt c (addCoord z (dirOff u))) || inCubes C2 (patAt c (addCoord z (dirOff u))))
          · rfl
          · rw [Bool.or_eq_true] at hw
            rcases hw with hw1 | hw2
            · rw [inCubes_eq_true] at hw1
              rcases hw1 with ⟨cA, hcA, hmA⟩
              rcases hB1 cA hcA cB hcB u hu with ⟨e, eu, _, hAe, hBeu, hgeom, hne⟩
              have h1 := matchesCube_bit cA (patAt c (addCoord z (dirOff u))) e.val hmA hAe
              have h2 := matchesCube_bit cB (patAt (globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) c) z) eu.val hmB' hBeu
              rw [testBit_patAt] at h1 h2
              have hyNoFlip := noCare1 c (addCoord z (dirOff u)) cA hcA hmA e hAe
              have hyEq : globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) c (addCoord z (dirOff eu)) =
                  c (addCoord z (dirOff eu)) := by
                rw [← hgeom z, globalMap_mkRule_false, hyNoFlip, Bool.xor_false]
              rw [hyEq, ← hgeom z] at h2
              exact False.elim (hne (h1.symm.trans h2))
            · rw [inCubes_eq_true] at hw2
              rcases hw2 with ⟨cA, hcA, hmA⟩
              rcases hOW cA hcA cB hcB u hu with ⟨e, eu, hm1e, hAe, hBeu, hgeom, hne⟩
              have h1 := matchesCube_bit cA (patAt c (addCoord z (dirOff u))) e.val hmA hAe
              have h2 := matchesCube_bit cB (patAt (globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) c) z) eu.val hmB' hBeu
              rw [testBit_patAt] at h1 h2
              let y := addCoord (addCoord z (dirOff u)) (dirOff e)
              have hyNotS2 : inCubes C2 (patAt c y) = false :=
                noCare2 c (addCoord z (dirOff u)) cA hcA hmA e hAe
              have hyNotS1 : inCubes C1 (patAt c y) = false := by
                cases hy1 : inCubes C1 (patAt c y)
                · rfl
                · rw [inCubes_eq_true] at hy1
                  rcases hy1 with ⟨cC, hcC, hmC⟩
                  have hne_m1 : cC.1.testBit (negDir e).val = true := by
                    rw [hC1_mask cC hcC, hm1_sym e, hm1e]
                  have hwNotS := noCare1 c y cC hcC hmC (negDir e) hne_m1
                  have hyback : addCoord y (dirOff (negDir e)) = addCoord z (dirOff u) :=
                    addCoord_dirOff_negDir (addCoord z (dirOff u)) e
                  rw [hyback] at hwNotS
                  have hwS2 : inCubes C2 (patAt c (addCoord z (dirOff u))) = true :=
                    (inCubes_eq_true C2 _).mpr ⟨cA, hcA, hmA⟩
                  rw [hwS2, Bool.or_true] at hwNotS
                  exact Bool.noConfusion hwNotS
              have hyNoFlip : (inCubes C1 (patAt c y) || inCubes C2 (patAt c y)) = false := by
                rw [hyNotS1, hyNotS2]; rfl
              have hyEq : globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) c (addCoord z (dirOff eu)) =
                  c (addCoord z (dirOff eu)) := by
                rw [← hgeom z, globalMap_mkRule_false]
                exact (hyNoFlip ▸ Bool.xor_false (c y))
              rw [hyEq, ← hgeom z] at h2
              exact False.elim (hne (h1.symm.trans h2))
        have hmB : matchesCube cB (patAt c z) = true := by
          rw [← hmB']
          apply matchesCube_of_agree cB _ _ (hC1_lt cB hcB)
          intro u hu
          rw [testBit_patAt, testBit_patAt, globalMap_mkRule_false, hcare u hu, Bool.xor_false]
        have htrue : inCubes C1 (patAt c z) = true := (inCubes_eq_true C1 _).mpr ⟨cB, hcB, hmB⟩
        rw [h] at htrue
        exact Bool.noConfusion htrue
    · rw [inCubes_eq_true] at h ⊢
      rcases h with ⟨cB, hcB, hmB⟩
      refine ⟨cB, hcB, ?_⟩
      rw [← hmB]
      apply matchesCube_of_agree cB _ _ (hC1_lt cB hcB)
      intro u hu
      rw [testBit_patAt, testBit_patAt, globalMap_mkRule_false, noCare1 c z cB hcB hmB u hu, Bool.xor_false]
  have hG2_pres_S1 : ∀ c z,
      inCubes C1 (patAt (globalMap (mkRule false (inCubes C2)) c) z) = inCubes C1 (patAt c z) := by
    intro c z
    cases h : inCubes C1 (patAt c z)
    · cases h' : inCubes C1 (patAt (globalMap (mkRule false (inCubes C2)) c) z)
      · rfl
      · rw [inCubes_eq_true] at h'
        rcases h' with ⟨cB, hcB, hmB'⟩
        have hcare : ∀ u : Fin 8, cB.1.testBit u.val = true →
            inCubes C2 (patAt c (addCoord z (dirOff u))) = false := by
          intro u hu
          cases hw : inCubes C2 (patAt c (addCoord z (dirOff u)))
          · rfl
          · rw [inCubes_eq_true] at hw
            rcases hw with ⟨cA, hcA, hmA⟩
            rcases hOW cA hcA cB hcB u hu with ⟨e, eu, _, hAe, hBeu, hgeom, hne⟩
            have h1 := matchesCube_bit cA (patAt c (addCoord z (dirOff u))) e.val hmA hAe
            have h2 := matchesCube_bit cB (patAt (globalMap (mkRule false (inCubes C2)) c) z) eu.val hmB' hBeu
            rw [testBit_patAt] at h1 h2
            have hyNoFlip : inCubes C2 (patAt c (addCoord (addCoord z (dirOff u)) (dirOff e))) = false :=
              noCare2 c (addCoord z (dirOff u)) cA hcA hmA e hAe
            have hyEq : globalMap (mkRule false (inCubes C2)) c (addCoord z (dirOff eu)) =
                c (addCoord z (dirOff eu)) := by
              rw [← hgeom z, globalMap_mkRule_false, hyNoFlip, Bool.xor_false]
            rw [hyEq, ← hgeom z] at h2
            exact False.elim (hne (h1.symm.trans h2))
        have hmB : matchesCube cB (patAt c z) = true := by
          rw [← hmB']
          apply matchesCube_of_agree cB _ _ (hC1_lt cB hcB)
          intro u hu
          rw [testBit_patAt, testBit_patAt, globalMap_mkRule_false, hcare u hu, Bool.xor_false]
        have htrue : inCubes C1 (patAt c z) = true := (inCubes_eq_true C1 _).mpr ⟨cB, hcB, hmB⟩
        rw [h] at htrue
        exact Bool.noConfusion htrue
    · rw [inCubes_eq_true] at h ⊢
      rcases h with ⟨cB, hcB, hmB⟩
      refine ⟨cB, hcB, ?_⟩
      rw [← hmB]
      apply matchesCube_of_agree cB _ _ (hC1_lt cB hcB)
      intro u hu
      have hnoS := noCare1 c z cB hcB hmB u hu
      rw [Bool.or_eq_false_iff] at hnoS
      rw [testBit_patAt, testBit_patAt, globalMap_mkRule_false, hnoS.2, Bool.xor_false]
  apply bijective_of_inverses
    (globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)))
    (fun y => globalMap (mkRule false (inCubes C2)) (globalMap (mkRule false (inCubes C1)) y))
  · intro y
    funext z
    have h1 := involution_of_selfBlocking C1 hC1_lt hB1 y z
    have h2 := hG2_pres_S1 (globalMap (mkRule false (inCubes C1)) y) z
    have h3 := involution_of_selfBlocking C2 hC2_mask hB2 (globalMap (mkRule false (inCubes C1)) y) z
    rw [globalMap_mkRule_false, h2, h3, globalMap_mkRule_false, globalMap_mkRule_false, ← h1]
    cases hy1 : inCubes C1 (patAt (globalMap (mkRule false (inCubes C1)) y) z)
    · cases y z <;> cases inCubes C2 (patAt (globalMap (mkRule false (inCubes C1)) y) z) <;> rfl
    · have hy2 := hSdisj _ hy1
      rw [hy2]
      cases y z <;> rfl
  · intro c
    have hG1F : globalMap (mkRule false (inCubes C1))
        (globalMap (mkRule false (fun p => inCubes C1 p || inCubes C2 p)) c) =
        globalMap (mkRule false (inCubes C2)) c := by
      funext z
      rw [globalMap_mkRule_false, hF_pres_S1 c z, globalMap_mkRule_false, globalMap_mkRule_false]
      cases h1 : inCubes C1 (patAt c z)
      · cases c z <;> cases inCubes C2 (patAt c z) <;> rfl
      · have h2 := hSdisj _ h1
        rw [h2]
        cases c z <;> rfl
    rw [hG1F]
    exact globalMap_involution C2 hC2_mask hB2 c

/-! ## 3. Pure-GMP Bit Checkers and Overlap Projections -/

noncomputable def bitD (x d : Nat) : Bool := Nat.beq (Nat.mod (Nat.div x d) 2) 1
noncomputable def bitN (x d : Nat) : Nat := Nat.mod (Nat.div x d) 2

theorem bitD_eq_testBit (x k : Nat) : bitD x (Nat.pow 2 k) = x.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [bitD, nat_div_eq, nat_mod_eq, nat_pow_eq]
  cases h : Nat.beq (x / 2 ^ k % 2) 1
  · have hne := (nat_beq_false_iff _ _).mp h
    simp only [hne, decide_false]
  · have heq := (nat_beq_iff _ _).mp h
    simp only [heq, decide_true]

theorem bitN_eq_of_testBit_eq (p q k1 k2 : Nat) (h : p.testBit k1 = q.testBit k2) :
    bitN p (Nat.pow 2 k1) = bitN q (Nat.pow 2 k2) := by
  have hd : bitD p (Nat.pow 2 k1) = bitD q (Nat.pow 2 k2) := by
    rw [bitD_eq_testBit, bitD_eq_testBit, h]
  simp only [bitD, bitN, nat_div_eq, nat_mod_eq, nat_pow_eq] at hd ⊢
  have hp : p / 2 ^ k1 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hq : q / 2 ^ k2 % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h1 : Nat.beq (p / 2 ^ k1 % 2) 1
  · rw [h1] at hd
    have h1' := (nat_beq_false_iff _ _).mp h1
    have h2' := (nat_beq_false_iff _ _).mp hd.symm
    omega
  · rw [h1] at hd
    have h1' := (nat_beq_iff _ _).mp h1
    have h2' := (nat_beq_iff _ _).mp hd.symm
    omega

noncomputable def rawBit (x i : Nat) : Bool := bitD x (Nat.pow 2 i)
theorem rawBit_eq_testBit (x i : Nat) : rawBit x i = x.testBit i := bitD_eq_testBit x i

noncomputable def fastMatchesCube (cu : Cube) (p : Nat) : Bool :=
  let m := cu.1; let v := cu.2
  Bool.and (boolEq (Bool.and (bitD p 1)   (bitD m 1))   (bitD v 1))   <|
  Bool.and (boolEq (Bool.and (bitD p 2)   (bitD m 2))   (bitD v 2))   <|
  Bool.and (boolEq (Bool.and (bitD p 4)   (bitD m 4))   (bitD v 4))   <|
  Bool.and (boolEq (Bool.and (bitD p 8)   (bitD m 8))   (bitD v 8))   <|
  Bool.and (boolEq (Bool.and (bitD p 16)  (bitD m 16))  (bitD v 16))  <|
  Bool.and (boolEq (Bool.and (bitD p 32)  (bitD m 32))  (bitD v 32))  <|
  Bool.and (boolEq (Bool.and (bitD p 64)  (bitD m 64))  (bitD v 64))  <|
           (boolEq (Bool.and (bitD p 128) (bitD m 128)) (bitD v 128))

theorem fastMatchesCube_eq (cu : Cube) (p : Nat) (h1 : cu.1 < 256) (h2 : cu.2 < 256) :
    fastMatchesCube cu p = matchesCube cu p := by
  have hiff : fastMatchesCube cu p = true ↔ matchesCube cu p = true := by
    simp only [fastMatchesCube, matchesCube, beq_iff_eq, Bool.and_eq_true, boolEq_iff]
    have h0  : bitD p 1   = p.testBit 0 := bitD_eq_testBit p 0
    have h1p : bitD p 2   = p.testBit 1 := bitD_eq_testBit p 1
    have h2p : bitD p 4   = p.testBit 2 := bitD_eq_testBit p 2
    have h3p : bitD p 8   = p.testBit 3 := bitD_eq_testBit p 3
    have h4p : bitD p 16  = p.testBit 4 := bitD_eq_testBit p 4
    have h5p : bitD p 32  = p.testBit 5 := bitD_eq_testBit p 5
    have h6p : bitD p 64  = p.testBit 6 := bitD_eq_testBit p 6
    have h7p : bitD p 128 = p.testBit 7 := bitD_eq_testBit p 7
    have h0m : bitD cu.1 1   = cu.1.testBit 0 := bitD_eq_testBit cu.1 0
    have h1m : bitD cu.1 2   = cu.1.testBit 1 := bitD_eq_testBit cu.1 1
    have h2m : bitD cu.1 4   = cu.1.testBit 2 := bitD_eq_testBit cu.1 2
    have h3m : bitD cu.1 8   = cu.1.testBit 3 := bitD_eq_testBit cu.1 3
    have h4m : bitD cu.1 16  = cu.1.testBit 4 := bitD_eq_testBit cu.1 4
    have h5m : bitD cu.1 32  = cu.1.testBit 5 := bitD_eq_testBit cu.1 5
    have h6m : bitD cu.1 64  = cu.1.testBit 6 := bitD_eq_testBit cu.1 6
    have h7m : bitD cu.1 128 = cu.1.testBit 7 := bitD_eq_testBit cu.1 7
    have h0v : bitD cu.2 1   = cu.2.testBit 0 := bitD_eq_testBit cu.2 0
    have h1v : bitD cu.2 2   = cu.2.testBit 1 := bitD_eq_testBit cu.2 1
    have h2v : bitD cu.2 4   = cu.2.testBit 2 := bitD_eq_testBit cu.2 2
    have h3v : bitD cu.2 8   = cu.2.testBit 3 := bitD_eq_testBit cu.2 3
    have h4v : bitD cu.2 16  = cu.2.testBit 4 := bitD_eq_testBit cu.2 4
    have h5v : bitD cu.2 32  = cu.2.testBit 5 := bitD_eq_testBit cu.2 5
    have h6v : bitD cu.2 64  = cu.2.testBit 6 := bitD_eq_testBit cu.2 6
    have h7v : bitD cu.2 128 = cu.2.testBit 7 := bitD_eq_testBit cu.2 7
    rw [h0, h1p, h2p, h3p, h4p, h5p, h6p, h7p,
        h0m, h1m, h2m, h3m, h4m, h5m, h6m, h7m,
        h0v, h1v, h2v, h3v, h4v, h5v, h6v, h7v]
    constructor
    · rintro ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 8
      · have hfin : ∀ k : Fin 8, (p.testBit k.val && cu.1.testBit k.val) = cu.2.testBit k.val := by
          apply fin8_ind <;> assumption
        exact hfin ⟨i, hi⟩
      · have hpow : 256 ≤ 2 ^ i := by
          calc 256 = 2 ^ 8 := by decide
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 hpow),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 hpow), Bool.and_false]
    · intro heq
      have htb : ∀ k, (p.testBit k && cu.1.testBit k) = cu.2.testBit k := fun k => by
        rw [← Nat.testBit_and, heq]
      exact ⟨htb 0, htb 1, htb 2, htb 3, htb 4, htb 5, htb 6, htb 7⟩
  cases hf : fastMatchesCube cu p <;> cases hm : matchesCube cu p
  · rfl
  · exact False.elim (Bool.noConfusion (hf.symm.trans (hiff.mpr hm)))
  · exact False.elim (Bool.noConfusion (hm.symm.trans (hiff.mp hf)))
  · rfl

noncomputable def overlapPairs : Fin 8 → List (Fin 8 × Fin 8)
  | ⟨0, _⟩ => [(⟨4, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨3, by decide⟩)]
  | ⟨1, _⟩ => [(⟨3, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩),
               (⟨5, by decide⟩, ⟨3, by decide⟩), (⟨7, by decide⟩, ⟨4, by decide⟩)]
  | ⟨2, _⟩ => [(⟨3, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨4, by decide⟩)]
  | ⟨3, _⟩ => [(⟨1, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩),
               (⟨6, by decide⟩, ⟨5, by decide⟩), (⟨7, by decide⟩, ⟨6, by decide⟩)]
  | ⟨4, _⟩ => [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
               (⟨5, by decide⟩, ⟨6, by decide⟩), (⟨6, by decide⟩, ⟨7, by decide⟩)]
  | ⟨5, _⟩ => [(⟨1, by decide⟩, ⟨3, by decide⟩), (⟨4, by decide⟩, ⟨6, by decide⟩)]
  | ⟨6, _⟩ => [(⟨0, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩),
               (⟨3, by decide⟩, ⟨5, by decide⟩), (⟨4, by decide⟩, ⟨7, by decide⟩)]
  | ⟨7, _⟩ => [(⟨1, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨6, by decide⟩)]

theorem overlapPairs_sound (u : Fin 8) :
    ∀ pr ∈ overlapPairs u, ∀ z : Coord,
      addCoord (addCoord z (dirOff u)) (dirOff pr.1) = addCoord z (dirOff pr.2) := by
  revert u
  apply fin8_ind <;>
    (intro pr hp ⟨x, y⟩;
     simp only [overlapPairs, List.mem_cons, List.not_mem_nil, or_false] at hp;
     rcases hp with rfl | rfl | rfl | rfl <;>
       (simp only [addCoord, dirOff, offsetOf, dirCell]; apply Prod.ext <;> omega))

noncomputable def blocksCube (cA cB : Cube) (u : Fin 8) (eMask : Nat) : Bool :=
  (overlapPairs u).any fun pr =>
    Bool.and (rawBit eMask pr.1.val) <|
    Bool.and (rawBit cA.1 pr.1.val) <|
    Bool.and (rawBit cB.1 pr.2.val) <|
             (Bool.xor (rawBit cA.2 pr.1.val) (rawBit cB.2 pr.2.val))

theorem blocksCube_sound (cA cB : Cube) (u : Fin 8) (eMask : Nat)
    (h : blocksCube cA cB u eMask = true) : Blocks cA cB u eMask := by
  rw [blocksCube, List.any_eq_true] at h
  rcases h with ⟨pr, hmem, hcond⟩
  simp only [Bool.and_eq_true, rawBit_eq_testBit] at hcond
  rcases hcond with ⟨hm1, hA, hB, hxor⟩
  have hne : cA.2.testBit pr.1.val ≠ cB.2.testBit pr.2.val := by
    intro heq; rw [heq, Bool.xor_self] at hxor; exact Bool.noConfusion hxor
  exact ⟨pr.1, pr.2, hm1, hA, hB, overlapPairs_sound u pr hmem, hne⟩

noncomputable def allDirs : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

theorem mem_allDirs (u : Fin 8) : u ∈ allDirs := by
  revert u
  apply fin8_ind <;> simp only [allDirs, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]

noncomputable def cubesBlock (cA cB : Cube) (eMask : Nat) : Bool :=
  allDirs.all fun u => Bool.or (Bool.not (rawBit cB.1 u.val)) (blocksCube cA cB u eMask)

theorem cubesBlock_sound (cA cB : Cube) (eMask : Nat) (h : cubesBlock cA cB eMask = true) :
    ∀ u : Fin 8, cB.1.testBit u.val = true → Blocks cA cB u eMask := by
  intro u hu
  rw [cubesBlock, List.all_eq_true] at h
  have h1 := h u (mem_allDirs u)
  rw [rawBit_eq_testBit, hu] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  exact blocksCube_sound cA cB u eMask h1

noncomputable def projL (u p : Nat) : Nat :=
  match u with
  | 0 => Nat.add (bitN p 16) (Nat.mul 2 (bitN p 64))
  | 1 => Nat.add (bitN p 8) (Nat.add (Nat.mul 2 (bitN p 16)) (Nat.add (Nat.mul 4 (bitN p 32)) (Nat.mul 8 (bitN p 128))))
  | 2 => Nat.add (bitN p 8) (Nat.mul 2 (bitN p 64))
  | 3 => Nat.add (bitN p 2) (Nat.add (Nat.mul 2 (bitN p 4)) (Nat.add (Nat.mul 4 (bitN p 64)) (Nat.mul 8 (bitN p 128))))
  | 4 => Nat.add (bitN p 1) (Nat.add (Nat.mul 2 (bitN p 2)) (Nat.add (Nat.mul 4 (bitN p 32)) (Nat.mul 8 (bitN p 64))))
  | 5 => Nat.add (bitN p 2) (Nat.mul 2 (bitN p 16))
  | 6 => Nat.add (bitN p 1) (Nat.add (Nat.mul 2 (bitN p 4)) (Nat.add (Nat.mul 4 (bitN p 8)) (Nat.mul 8 (bitN p 16))))
  | _ => Nat.add (bitN p 2) (Nat.mul 2 (bitN p 8))

noncomputable def projR (u q : Nat) : Nat :=
  match u with
  | 0 => Nat.add (bitN q 2) (Nat.mul 2 (bitN q 8))
  | 1 => Nat.add (bitN q 1) (Nat.add (Nat.mul 2 (bitN q 4)) (Nat.add (Nat.mul 4 (bitN q 8)) (Nat.mul 8 (bitN q 16))))
  | 2 => Nat.add (bitN q 2) (Nat.mul 2 (bitN q 16))
  | 3 => Nat.add (bitN q 1) (Nat.add (Nat.mul 2 (bitN q 2)) (Nat.add (Nat.mul 4 (bitN q 32)) (Nat.mul 8 (bitN q 64))))
  | 4 => Nat.add (bitN q 2) (Nat.add (Nat.mul 2 (bitN q 4)) (Nat.add (Nat.mul 4 (bitN q 64)) (Nat.mul 8 (bitN q 128))))
  | 5 => Nat.add (bitN q 8) (Nat.mul 2 (bitN q 64))
  | 6 => Nat.add (bitN q 8) (Nat.add (Nat.mul 2 (bitN q 16)) (Nat.add (Nat.mul 4 (bitN q 32)) (Nat.mul 8 (bitN q 128))))
  | _ => Nat.add (bitN q 16) (Nat.mul 2 (bitN q 64))

theorem projL_negDir (u : Fin 8) (p : Nat) : projL (negDir u).val p = projR u.val p := by
  revert u; apply fin8_ind <;> rfl

theorem projR_negDir (u : Fin 8) (q : Nat) : projR (negDir u).val q = projL u.val q := by
  revert u; apply fin8_ind <;> rfl

theorem testBit_255 (k : Fin 8) : (255 : Nat).testBit k.val = true := by
  revert k; apply fin8_ind <;> rfl

theorem blocks_of_pair_ne (p q : Nat) (u e eu : Fin 8) (hmem : (e, eu) ∈ overlapPairs u)
    (hne : p.testBit e.val ≠ q.testBit eu.val) : Blocks (255, p) (255, q) u 255 :=
  ⟨e, eu, testBit_255 e, testBit_255 e, testBit_255 eu, overlapPairs_sound u (e, eu) hmem, hne⟩

theorem proj_ne_imp_blocks (p q : Nat) (u : Fin 8) (hne : projL u.val p ≠ projR u.val q) :
    Blocks (255, p) (255, q) u 255 := by
  revert u hne
  apply fin8_ind
  · intro hne
    by_cases h1 : p.testBit 4 = q.testBit 1
    · by_cases h2 : p.testBit 6 = q.testBit 3
      · exfalso; apply hne
        simp only [projL, projR]
        rw [bitN_eq_of_testBit_eq p q 4 1 h1, bitN_eq_of_testBit_eq p q 6 3 h2]
      · exact blocks_of_pair_ne p q ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨3, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨1, by decide⟩ (by simp [overlapPairs]) h1
  · intro hne
    by_cases h1 : p.testBit 3 = q.testBit 0
    · by_cases h2 : p.testBit 4 = q.testBit 2
      · by_cases h3 : p.testBit 5 = q.testBit 3
        · by_cases h4 : p.testBit 7 = q.testBit 4
          · exfalso; apply hne
            simp only [projL, projR]
            rw [bitN_eq_of_testBit_eq p q 3 0 h1, bitN_eq_of_testBit_eq p q 4 2 h2,
                bitN_eq_of_testBit_eq p q 5 3 h3, bitN_eq_of_testBit_eq p q 7 4 h4]
          · exact blocks_of_pair_ne p q ⟨1, by decide⟩ ⟨7, by decide⟩ ⟨4, by decide⟩ (by simp [overlapPairs]) h4
        · exact blocks_of_pair_ne p q ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨3, by decide⟩ (by simp [overlapPairs]) h3
      · exact blocks_of_pair_ne p q ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ (by simp [overlapPairs]) h1
  · intro hne
    by_cases h1 : p.testBit 3 = q.testBit 1
    · by_cases h2 : p.testBit 6 = q.testBit 4
      · exfalso; apply hne
        simp only [projL, projR]
        rw [bitN_eq_of_testBit_eq p q 3 1 h1, bitN_eq_of_testBit_eq p q 6 4 h2]
      · exact blocks_of_pair_ne p q ⟨2, by decide⟩ ⟨6, by decide⟩ ⟨4, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩ (by simp [overlapPairs]) h1
  · intro hne
    by_cases h1 : p.testBit 1 = q.testBit 0
    · by_cases h2 : p.testBit 2 = q.testBit 1
      · by_cases h3 : p.testBit 6 = q.testBit 5
        · by_cases h4 : p.testBit 7 = q.testBit 6
          · exfalso; apply hne
            simp only [projL, projR]
            rw [bitN_eq_of_testBit_eq p q 1 0 h1, bitN_eq_of_testBit_eq p q 2 1 h2,
                bitN_eq_of_testBit_eq p q 6 5 h3, bitN_eq_of_testBit_eq p q 7 6 h4]
          · exact blocks_of_pair_ne p q ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩ (by simp [overlapPairs]) h4
        · exact blocks_of_pair_ne p q ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨5, by decide⟩ (by simp [overlapPairs]) h3
      · exact blocks_of_pair_ne p q ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ (by simp [overlapPairs]) h1
  · intro hne
    by_cases h1 : p.testBit 0 = q.testBit 1
    · by_cases h2 : p.testBit 1 = q.testBit 2
      · by_cases h3 : p.testBit 5 = q.testBit 6
        · by_cases h4 : p.testBit 6 = q.testBit 7
          · exfalso; apply hne
            simp only [projL, projR]
            rw [bitN_eq_of_testBit_eq p q 0 1 h1, bitN_eq_of_testBit_eq p q 1 2 h2,
                bitN_eq_of_testBit_eq p q 5 6 h3, bitN_eq_of_testBit_eq p q 6 7 h4]
          · exact blocks_of_pair_ne p q ⟨4, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩ (by simp [overlapPairs]) h4
        · exact blocks_of_pair_ne p q ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ (by simp [overlapPairs]) h3
      · exact blocks_of_pair_ne p q ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [overlapPairs]) h1
  · intro hne
    by_cases h1 : p.testBit 1 = q.testBit 3
    · by_cases h2 : p.testBit 4 = q.testBit 6
      · exfalso; apply hne
        simp only [projL, projR]
        rw [bitN_eq_of_testBit_eq p q 1 3 h1, bitN_eq_of_testBit_eq p q 4 6 h2]
      · exact blocks_of_pair_ne p q ⟨5, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ (by simp [overlapPairs]) h1
  · intro hne
    by_cases h1 : p.testBit 0 = q.testBit 3
    · by_cases h2 : p.testBit 2 = q.testBit 4
      · by_cases h3 : p.testBit 3 = q.testBit 5
        · by_cases h4 : p.testBit 4 = q.testBit 7
          · exfalso; apply hne
            simp only [projL, projR]
            rw [bitN_eq_of_testBit_eq p q 0 3 h1, bitN_eq_of_testBit_eq p q 2 4 h2,
                bitN_eq_of_testBit_eq p q 3 5 h3, bitN_eq_of_testBit_eq p q 4 7 h4]
          · exact blocks_of_pair_ne p q ⟨6, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ (by simp [overlapPairs]) h4
        · exact blocks_of_pair_ne p q ⟨6, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ (by simp [overlapPairs]) h3
      · exact blocks_of_pair_ne p q ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨4, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ (by simp [overlapPairs]) h1
  · intro hne
    by_cases h1 : p.testBit 1 = q.testBit 4
    · by_cases h2 : p.testBit 3 = q.testBit 6
      · exfalso; apply hne
        simp only [projL, projR]
        rw [bitN_eq_of_testBit_eq p q 1 4 h1, bitN_eq_of_testBit_eq p q 3 6 h2]
      · exact blocks_of_pair_ne p q ⟨7, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ (by simp [overlapPairs]) h2
    · exact blocks_of_pair_ne p q ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨4, by decide⟩ (by simp [overlapPairs]) h1

/-! ## 4. Base-2048 Non-Carrying Arithmetic and Zero-Loop `adjB` Verification -/

noncomputable def digitB (x i : Nat) : Nat := Nat.mod (Nat.div x (Nat.pow 2048 i)) 2048

theorem digitB_zero (i : Nat) : digitB 0 i = 0 := by
  simp only [digitB, nat_div_eq, nat_mod_eq, Nat.zero_div, Nat.zero_mod]

theorem digitB_pow (v k : Nat) :
    digitB (Nat.pow 2048 v) k = if v = k then 1 else 0 := by
  simp only [digitB, nat_div_eq, nat_mod_eq, nat_pow_eq]
  by_cases h : v = k
  · subst h
    have hp : 0 < 2048 ^ v := Nat.pow_pos (by decide)
    rw [if_pos rfl, Nat.div_self hp]
  · rw [if_neg h]
    by_cases hlt : v < k
    · have hle : 2048 ^ v < 2048 ^ k := Nat.pow_lt_pow_right (by decide) hlt
      rw [Nat.div_eq_of_lt hle]
    · have hsub : v = k + (v - k) := by omega
      have hsub2 : v - k = (v - k - 1) + 1 := by omega
      have hp : 0 < 2048 ^ k := Nat.pow_pos (by decide)
      rw [hsub, Nat.pow_add, Nat.mul_div_cancel_left _ hp, hsub2, Nat.pow_succ]
      exact Nat.mul_mod_left _ 2048

theorem digitB_add (a b : Nat)
    (hnc : ∀ k, digitB a k + digitB b k < 2048) :
    ∀ k, digitB (Nat.add a b) k = digitB a k + digitB b k := by
  intro k
  induction k generalizing a b with
  | zero =>
    have h0 := hnc 0
    simp only [digitB, nat_add_eq, nat_div_eq, nat_mod_eq, nat_pow_eq, Nat.pow_zero, Nat.div_one] at h0 ⊢
    omega
  | succ k ih =>
    have h0 := hnc 0
    simp only [digitB, nat_div_eq, nat_mod_eq, nat_pow_eq, Nat.pow_zero, Nat.div_one] at h0
    have hdiv_add : (a + b) / 2048 = a / 2048 + b / 2048 := by omega
    have hshift : ∀ x j, digitB (x / 2048) j = digitB x (j + 1) := by
      intro x j
      simp only [digitB, nat_div_eq, nat_mod_eq, nat_pow_eq, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [nat_add_eq, ← hshift (a + b) k, hdiv_add, ← hshift a k, ← hshift b k]
    apply ih
    intro j
    rw [hshift a j, hshift b j]
    exact hnc (j + 1)

theorem digitB_eq_zero_of_lt (x n k : Nat) (hx : x < 2048 ^ n) (hk : n ≤ k) :
    digitB x k = 0 := by
  have hle : 2048 ^ n ≤ 2048 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : x < 2048 ^ k := Nat.lt_of_lt_of_le hx hle
  simp only [digitB, nat_div_eq, nat_mod_eq, nat_pow_eq, Nat.div_eq_of_lt hlt, Nat.zero_mod]

noncomputable def rangeAll : Nat → Nat → Nat → (Nat → Bool) → Bool
  | _, _, 0, _ => true
  | _, lo, 1, f => f lo
  | 0, _, _, _ => false
  | fuel + 1, lo, len, f =>
    let half := Nat.div len 2
    Bool.and (rangeAll fuel lo half f) (rangeAll fuel (Nat.add lo half) (Nat.sub len half) f)

theorem rangeAll_spec (f : Nat → Bool) (fuel lo len : Nat) (h : rangeAll fuel lo len f = true) :
    ∀ i, lo ≤ i → i < lo + len → f i = true := by
  induction fuel generalizing lo len with
  | zero =>
    match len with
    | 0 => intro i h1 h2; omega
    | 1 =>
      intro i h1 h2
      have hi : i = lo := by omega
      rw [hi]; exact h
    | _ + 2 => simp only [rangeAll] at h; exact Bool.noConfusion h
  | succ k ih =>
    match len with
    | 0 => intro i h1 h2; omega
    | 1 =>
      intro i h1 h2
      have hi : i = lo := by omega
      rw [hi]; exact h
    | n + 2 =>
      simp only [rangeAll, Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_div_eq] at h
      intro i h1 h2
      by_cases hi : i < lo + (n + 2) / 2
      · exact ih lo ((n + 2) / 2) h.1 i h1 hi
      · exact ih (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) h.2 i (by omega) (by omega)

noncomputable def valid8Pat (i : Nat) : Nat :=
  (cond (Nat.ble i 69) (cond (Nat.ble i 34) (cond (Nat.ble i 17) (cond (Nat.ble i 8) (cond (Nat.ble i 4) (cond (Nat.ble i 2) (cond (Nat.ble i 1) (cond (Nat.ble i 0) 3 6) 9) (cond (Nat.ble i 3) 12 13)) (cond (Nat.ble i 6) (cond (Nat.ble i 5) 17 20) (cond (Nat.ble i 7) 21 25))) (cond (Nat.ble i 13) (cond (Nat.ble i 11) (cond (Nat.ble i 10) (cond (Nat.ble i 9) 26 27) 28) (cond (Nat.ble i 12) 29 30)) (cond (Nat.ble i 15) (cond (Nat.ble i 14) 34 35) (cond (Nat.ble i 16) 38 39)))) (cond (Nat.ble i 26) (cond (Nat.ble i 22) (cond (Nat.ble i 20) (cond (Nat.ble i 19) (cond (Nat.ble i 18) 40 44) 45) (cond (Nat.ble i 21) 48 49)) (cond (Nat.ble i 24) (cond (Nat.ble i 23) 52 53) (cond (Nat.ble i 25) 56 57))) (cond (Nat.ble i 30) (cond (Nat.ble i 28) (cond (Nat.ble i 27) 58 59) (cond (Nat.ble i 29) 60 61)) (cond (Nat.ble i 32) (cond (Nat.ble i 31) 62 63) (cond (Nat.ble i 33) 65 67))))) (cond (Nat.ble i 52) (cond (Nat.ble i 43) (cond (Nat.ble i 39) (cond (Nat.ble i 37) (cond (Nat.ble i 36) (cond (Nat.ble i 35) 68 69) 70) (cond (Nat.ble i 38) 71 74)) (cond (Nat.ble i 41) (cond (Nat.ble i 40) 75 78) (cond (Nat.ble i 42) 79 82))) (cond (Nat.ble i 48) (cond (Nat.ble i 46) (cond (Nat.ble i 45) (cond (Nat.ble i 44) 83 86) 87) (cond (Nat.ble i 47) 88 89)) (cond (Nat.ble i 50) (cond (Nat.ble i 49) 92 93) (cond (Nat.ble i 51) 96 97)))) (cond (Nat.ble i 61) (cond (Nat.ble i 57) (cond (Nat.ble i 55) (cond (Nat.ble i 54) (cond (Nat.ble i 53) 98 99) 100) (cond (Nat.ble i 56) 101 102)) (cond (Nat.ble i 59) (cond (Nat.ble i 58) 103 106) (cond (Nat.ble i 60) 110 111))) (cond (Nat.ble i 65) (cond (Nat.ble i 63) (cond (Nat.ble i 62) 114 115) (cond (Nat.ble i 64) 118 119)) (cond (Nat.ble i 67) (cond (Nat.ble i 66) 120 121) (cond (Nat.ble i 68) 124 125)))))) (cond (Nat.ble i 104) (cond (Nat.ble i 87) (cond (Nat.ble i 78) (cond (Nat.ble i 74) (cond (Nat.ble i 72) (cond (Nat.ble i 71) (cond (Nat.ble i 70) 130 131) 134) (cond (Nat.ble i 73) 135 136)) (cond (Nat.ble i 76) (cond (Nat.ble i 75) 137 140) (cond (Nat.ble i 77) 141 144))) (cond (Nat.ble i 83) (cond (Nat.ble i 81) (cond (Nat.ble i 80) (cond (Nat.ble i 79) 145 149) 152) (cond (Nat.ble i 82) 153 154)) (cond (Nat.ble i 85) (cond (Nat.ble i 84) 155 156) (cond (Nat.ble i 86) 157 158)))) (cond (Nat.ble i 96) (cond (Nat.ble i 92) (cond (Nat.ble i 90) (cond (Nat.ble i 89) (cond (Nat.ble i 88) 159 162) 163) (cond (Nat.ble i 91) 166 167)) (cond (Nat.ble i 94) (cond (Nat.ble i 93) 168 169) (cond (Nat.ble i 95) 172 173))) (cond (Nat.ble i 100) (cond (Nat.ble i 98) (cond (Nat.ble i 97) 176 177) (cond (Nat.ble i 99) 180 181)) (cond (Nat.ble i 102) (cond (Nat.ble i 101) 184 185) (cond (Nat.ble i 103) 186 187))))) (cond (Nat.ble i 122) (cond (Nat.ble i 113) (cond (Nat.ble i 109) (cond (Nat.ble i 107) (cond (Nat.ble i 106) (cond (Nat.ble i 105) 188 190) 192) (cond (Nat.ble i 108) 193 194)) (cond (Nat.ble i 111) (cond (Nat.ble i 110) 195 196) (cond (Nat.ble i 112) 197 198))) (cond (Nat.ble i 118) (cond (Nat.ble i 116) (cond (Nat.ble i 115) (cond (Nat.ble i 114) 199 202) 203) (cond (Nat.ble i 117) 206 207)) (cond (Nat.ble i 120) (cond (Nat.ble i 119) 210 211) (cond (Nat.ble i 121) 215 216)))) (cond (Nat.ble i 131) (cond (Nat.ble i 127) (cond (Nat.ble i 125) (cond (Nat.ble i 124) (cond (Nat.ble i 123) 217 220) 221) (cond (Nat.ble i 126) 225 226)) (cond (Nat.ble i 129) (cond (Nat.ble i 128) 227 228) (cond (Nat.ble i 130) 229 230))) (cond (Nat.ble i 135) (cond (Nat.ble i 133) (cond (Nat.ble i 132) 234 235) (cond (Nat.ble i 134) 238 242)) (cond (Nat.ble i 137) (cond (Nat.ble i 136) 243 246) (cond (Nat.ble i 138) 249 252)))))))

noncomputable def rmTable (u k : Nat) : Nat :=
  (cond (Nat.ble u 3) (cond (Nat.ble u 1) (cond (Nat.ble u 0) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 29723900961596170189751962905341956613186077851329166555577418769352352747134798192738693641418316048243543449906990743529906392562092769087059882509921061907161642516280692309819537281550849117082765177216527672057776200723129792257576437306558168016970275058061229508479452166691742041799406532554260501989429333784020229163069334317074710553583037872438937118303205283873001256140850839918576909764881687185971215421470985420800 4491749986911200250327057962947552238446911236457202731672684086345435702745302396070802472049161927032887003882366624017619166282890342095764594765624069793960493724660296778288936289212382460147898667324898010267871046581631820516117872870229087701548763070998343011449165467776368896016038036420595285241324950012958696111600965685975360571305982179488759105988522427916427012164144963331435471361621716064476824187697698236094685116438161018507495425) (cond (Nat.ble k 2) 18839760447544844718935619071014463872363582860019632554715997210251472245839155126472440595145320051968520366117370536759939505765012730456705357171249937923970529797389790306517716071833788100508101385170140296855195455631906590142326295497045845461794561314663665989416696248960298472957820825749021735694270480447883297273433926996716603382061536237008657530790670553382400649049264077282101582963508191792883247948124893668301284705396055220298174055841792 522908520292397617626261562477511046451533916764283262299837589811061554838447260428689677334065323661343302318682242481405055232825878147471846735124278083478146279861486368272160099000902860442783297913812046909043449652385515998308670645576595516004377590354915338148106040992448758398346831923458227796713023425465547692740786677995122310499791319991130423813800401099362777460637698544475271271214514626140656453980939856534869740049399808)) (cond (Nat.ble k 7) (cond (Nat.ble k 3) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 3458628712844765018311492773359360516229024449585949240367652775322357675211101863351966378788135268770275140506729728089649344705825529359499012836519579458639680418051729090591683601083009542017938669717291441811053519842657805263767867799813026009364995338596949537447840579877849821607805165646733521291209822909859965953842836326599614564819308818846310383266404881536463895614624265007842363351299532713208198463488 7083273292689629951234856297248551079112294137705368568662230407123941487864016124275863366472830333930372683888002952243769696573591803084467796964523530704724054138813608244819984810927363988711136627991801033992463837533786148093115197579042989685920202392771106660181815137962112246057577757542175217802396142256149269629452353839478691190554603702332229020488540780212634384004040573215521683308229221693381244386017281) (cond (Nat.ble k 2) 60844854281464393037791565223884363336345624065954156972061220138028188217987060297963009682330538313575419636781437613276881243194204790059270565936752702248227809598838064283421066297407730418711972914811949968950820993118597452890840918844054848863364437673807166071939330415218723622612936290607737266231111522220654778063735760847521279669210773546388944825289075497604055123143315149940573037676023178316917809635953736369047552 29709394421349681756905405205037586945354674513912105767170774027230320487594632645018850885989344063310688598441968005982260417255734666052829073195270904611266305420989076582255371382820946719204418959056859890872126104627245353908278795895757953384280311014775062119160208659235229550978400890281300085237550071284046168920761538287697643683539303771012368319848989900163127027958323508525807032982146743345873097033572151197696)) (cond (Nat.ble k 5) (cond (Nat.ble k 4) 124610231859044655591715368673109971075248892732399599567310861439648449254394675489795066922049804416755045568655063643441235772377121680801559460334406775770428264309090505277439653528083338745900198792707850882276364373662445621124810859082193519697669260009822465056734479227224536720117330708706730545452422143875386322606119152051270428906419139829454468341851242053821395942220353874061449506438050318948976780931564211039568396288 255201754847323454651833075042529220762109732315954379913852644228400024073000295403100297056357999445514333324605570341767650861828345202281593774764865076777837085305017354808196410425514677751603607127465678606901994237260688632063612639395548262607762833526534523278573424781064609227583627313664376783437810192925785089464507991361077805506056759967281421923898624484305246792459223477485787047040012206870262775681810798409929604464640) (cond (Nat.ble k 6) 522653193927318435126954137687099844120800731783074570063570215379763249301504604985549408371421182864413354648792208059940148965024450974272704050718443677241010350704675542647186248551454060035284187397049709786935284197909890318466278685482087625886431346873316285559675992740296610940066485404362410659854284025469738869322545190339527269709298534051395793429384595663099066403053697743147483933880090114516635406268014547849334936418910208 5456753954476208465864420400753061678869518613094966128971146775968406863162130046171977421078748723746853709799294369236737647251167742023286119050261973446031295952573778415267534347558631356110545292691246505770880459823987494733939337465629923992015295296171978590828054705180197024288801352642205375611934849151852778281153456203414351784081082350076667856945518594459710547329760100352))) (cond (Nat.ble k 11) (cond (Nat.ble k 9) (cond (Nat.ble k 8) 1070393741163148155140002073983180480759399898691736730660167145910553864193949991351922444990575183511714216324663892514086273973250280109348278844070010160799133157398749338943401360173745836618947711675417449669706276955843871424861748200385701416101625537378149065818517692834529179579079954252588628686691044948202200629400554053678660567541012256331662462574015865760664029514578821367144149110561995161469172479513456653022892305007834562560 2192166381902127421726724247517553624595250992520676824392022314824814313869209582288737167340697975831990715032911651868848689097216573663945275072655380809316624706352638646156085985635831473395604913511254936923558455205568248678116860314389916500176129100550449286796324234925115759777955746309301511550343260053918106889012334701933896842323993100967244723351584493077839932445857426159911217378430966090688865238043559225390883476684842203086848) (cond (Nat.ble k 10) 4489556750135556959696331258915949823171074032682346089481702147173243372872105242068106353482876065491603252069816002227109708896825191222488235156072122994012231829994423921263245066026383099994062283667064700327626627349608590133416561215209189558194607360420690435366355210958523230670031519143856011715212202783881000807814356175038903785503608893985336528883640342688839322656808734778874871447514134491867168434342301046505671195242977670599802880 46873159553587976341932035982459227365230873389012313732317587060800305989359564845499764461707009689571254250507085097471561904229253077888447678997691190802575028649503693761422320616264500531381646443052750541734551373563643534267764389267669045189337269611897134179126174786181398627054216929168743300901440921906101237147643219159934487169118570736574014969953665104147862311782082533207750737920)) (cond (Nat.ble k 13) (cond (Nat.ble k 12) 95996230765748175548276809692076497643992828700697218523786418417195981875648752634211709983614710897067501183219965987544498897804324023902220872343072303519818371045388134908125171571390080225241530213213680813054574594240612245793067546612366319542895741334194541172614437986603134775252439033178845826485794624985121632160114011757994936062786811932921394160904526704798606255727678247117245799989248 9194612224277620653458086418259865237854359618933641391539134249674325298548320908422656709246109210030340174823901589932001998883107566711843855754038618541492499243232602007044331665626287059003470626609269888902797080151697934366352370405493875697111737154431465868368741389180964358325277510010669510765609642903619213126375072785612515037744700290942664398308764433722440186008573750570254460247972512202073342081843965892954886924300460779809070383104) (cond (Nat.ble k 14) 18830565835320567098282160984596204007125728499576097569872146943333018211426961220449600940536031662142136679041597869706869524732942671490694652259113508092685117610360308222616631249430352364781205064718732692547937307770985876570280940148669712349041706725528120886599697311713385362471693095415301076683464631877703652682451234428218612652349074531135832168531245233327868492346504545838171282981919302729637985277588409465811040646122658776369508535762944 824601343356314901903031533565368775422340500256049451915656129379409999759829607530622426417719164646547959213435628827451743394222063941805747866778797409109460391188247727198013585083982441502156620242173876651664581940420147333923857262561329011608465355135721642120533522254701844911257578327171471320460659784580502485887595657531050053694435945397950047762765202923078098230773573358489524348398115347234816))))) (cond (Nat.ble u 2) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 29723900961596170189751962905341956613186077851329166555577418769352352747134798192738693641418316034653922602360210255990956410016571211137442740983424434819543275959542193483650123608812031828426441630670089096869832722117098989858241534635296202615404325247314596333206372946344258077511790437367409191961556974060808489039828101732741797101147787729477393913205280113756446488114740673481666520772242811937549041706979272163328 522908520353242457408272440948272239833971143520982965402082852884489322849635924674316461311017593074343739382764853125729085549307480097747390824233876204461065602207993688742629178555026457601585902994480612095082512348696281549013693471872218128891545774683584717157383640812886624573819132351559168755603400179895608824494602852469740511466068571627476972108175890802450501162960571590107957444134259017110444171458978404839878017184434177) (cond (Nat.ble k 2) 18839760447544844718935619071014463872363582860019632554715997210251472245839155126472440595145320051968520366117370536759939505778602351304252137658788887906516051355339407448044212698921406467064839883996309710527934272920562913688872734072233788940400592117063000892087958214361864422768567458924294814914617964412170913368620778306744475741784747977131898763375003466834835899192225620487199508133624746560909358114561804057293923580644477394012665769099264 4491749986911200250266213123165541359976150043074765504915984383243190439671874628059613807803535143055934734469366186953536555638566311779282992815348525704850895603677377455942428968741913380593775070166095405187202481395592757819807107319524064875253140458111174827120496088767091296195600170245122984813224009054068319357170904554221544396831363978522481854352175879622051522461057239629112598315989029891557079796727910518616646568133152741372461056)) (cond (Nat.ble k 7) (cond (Nat.ble k 3) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 290432989937083513656846493133617360344118619744498477602488655035695742621878403103034521805738408299161419635358218596654286928957031005692229218247411664303143770398963791422365137335050258327606508605774877053856780980569384184965698129987965055185079648305737591369603783589888 594806763391147035977282752751119808549457383568100628201046169291732223451373948147340657423239004268252674935913478913344744690825916135993170478635962234508013902263878070310731869560507591594133862011047029399124374595853364258871090533959730511309423932093575972905319524233904128) (cond (Nat.ble k 2) 1218164251425069129664957812399568432739816934864051626152795022971727902573510229877077905209256403806445155858491225707797381367545473362739735692300620661851601328294799710749441548476953296946941400156416283117579241321013263880338087150694356177229714613152334052647447806835194595328 2494800386918541577553833599794316150251145082601577730360924207046098744470548950788255549868557114995599679198190030249569037040733129446890978697831671115472079520347749807614856291280800352147335987520340547824802286225435164426932402484622018615003372232377883207246461916476296403091457)) (cond (Nat.ble k 5) (cond (Nat.ble k 4) 489378619942804373736766399793480949939543282065603738942660088937888434145697568680127692951667445525407967781508875390989014712658810724299719247690062871053122316148123607429874225733835154339411337246276472017773289605137445544715352761209025882339589251099310622050344330833938494995733488067618380200156430286915913366121811688532959557582848 56971183118848081582357435303469297822405716166468342847184439217975512745536402234718590732721615914604582161085738636332071110759040140037868676314178306618636298231726402984999203870545406242506016907975435343413157894077857707265432740639775416960022686404423691905595413355290394612151770256527152086930164477616113278822341807177728) (cond (Nat.ble k 6) 1002247413759483341439219102526094820406919927425381054293835926048698920027865728425343179698732902608634009762351066393612703297324248585324300004494836786410099446839850309804315899207904947554682216181198639458695846047743106012940495249747268399476302847538073021509826747736290150083654700586337559200147656216958248775246535953556647675418378240 238954404268933865125126537965647370348230661438329922041345211057551530559871387516831114779302324964834292070457931580283568728205791283948801833307379961190628962480466352758774887775105726273673074244002046713374782863887422776316823193979829937569064735205634010890833321464976506259717880507517539804610690290479205706827281971138944565248))) (cond (Nat.ble k 11) (cond (Nat.ble k 9) (cond (Nat.ble k 8) 402637470681931401443015164275524914450687377493246476060752276094336076975403345324030259232040044664995297894189859296443770295881074062840923886887014876358268216230939530109432910036111299701956612689772575793806650526865017817935902915608832352659292534200663721029406867919081640629813837378664614604003410344911901437403679506903059392815977543793531597906455027854831616568315800137848456091419579252736 824601539956595510155295056436275024795007749106168782972420661441200285645626051223613970907218011473910370087300831839116841565964439680698212120344606466781733306840964157664118599753955941789607142788654235225716020279019556491132729171166888658246231110042959300668225265498279200009858738951505130727787325048570239966918580404452161855492582400955711678170747669304367351648778306391905625153376922565083136) (cond (Nat.ble k 10) 11175434763198552022095694047617426894443342550319067752520689354470326997340881698300465196719538826657749986725503485732980238898690560940580177180017965669969282965132534486715236670012245505497112565234244938641757778750804795301998670219818829054364746826885893532025761805324042545807211493753169681579920575045772019082370585422566201342226831144706492010286476862934445290682909003350016 46896046843983006976473287963868747855510693354555367183074749432598247636064828477359391040915607712420463287541429611164845562561820309965191631310614097501733586812677915464384380946066284671250831865614341276594259266665527062218906318360847460529206894310268340328908456490011338555894389891723870231115618136402238395729403359427108304378312586971066190812609691969759575051280453610165711667200)) (cond (Nat.ble k 13) (cond (Nat.ble k 12) 18830565835320567098282160984596218513665973299224990296464846514956574033273127501372469421810037381423622037321770855707444524601767608024198445715334460370470666722126961456166819557192971047837317876791087433377198661862425464439753347050171719769376622691494627401089956207932135504149601214511402616457820182092520007230075155472388606380062041938007860845278110420804423591465022678226475187502429740520560474460507756894402906313312204104911086843592704 9194612224277620653458086447969259659205730159390043729215210351346218816806241946090155620972993843551713270554374351312067085695050234588012295627005980978924690827474964220326752042168450038967024600141363534421459808377273985074011733864001462742474675745164603674833400775871908573345589486974832861152165520262827429756379254961224073829474615143844240092476454254774183390043122370765937060488717023983117448911471679861548301606713257295786671079424) (cond (Nat.ble k 14) 4489557821051951441442881532864561142620878423937951877807248667133804088564937592690264997092357044653327552718651687318288281060071411460873524656084867921056993563882651218116763581779297257541553251465855242543587779385912846705646413556650451377542074908798938566521270290658015552091509666028760214697884506554317780500459529244393287697233948711587161837387767059971234721246762529485814232927714026308999560131657154963217838495604939863944593408 2192166382157329176574047709252658303543858970784723733660662093699028966116298656189262447906761814705025029842398120037937084745534840573316600550574156114072489426994024156320561850748342609110019714690034900413408215335473892623964095356021387321477091135811152491735253168502426398141945937172810858243588807708030880970822416208382442828165186425719603760440744837605632159225042374680219419663923698697618150883413200426258861420895873936654336)))))) (cond (Nat.ble u 5) (cond (Nat.ble u 4) (cond (Nat.ble k 7) (cond (Nat.ble k 3) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 124391517505335785411444082555628182963075084611123867966588062037680584837677245792256 521735839438670248845505651943851981499307389118576279866371511913778066655154998415621881857) (cond (Nat.ble k 2) 2188318718300972379443356986826615437782751877265331140975595879218270379925165008120900162158592000 9178473953444641654864398465769484651742503247667790049230357484791915203177775561408522278530061350995968)) (cond (Nat.ble k 5) (cond (Nat.ble k 4) 723300575174142206406090502209660311500865520673000759207553239097792093542411062339176606640425468433613759618787232522629979843540691597417271826582403451509254224913077131581253875947253383557232015119743016967151288320 41114877556889456469538194419261958434349425392453126390496107845801510385035073964647459613979124892718765876186471193362016710187922784214248171278244845081662777523976120246093852439176200877894286159380480) (cond (Nat.ble k 6) 3033742495655205352897891017779987083169326528896221728897168530630027459498170373089707459641274289836561778596384324279567004641302337320564344589592010747395441590874484200479261520226911834939647199456045740920170230885384192 172448295396371679612076801236119964958729338562187720911391426962275297060168723115217953073633885952307138023246586677448043063542629010970643485058261417732442551686580572244454717756255175233032751294303684263936))) (cond (Nat.ble k 11) (cond (Nat.ble k 9) (cond (Nat.ble k 8) 56998987489737724091187643328414166120324949780918772075656136646466058210914808343196002439144309935386111974256780599453488855059051337772400164072841541812853479600914370555430519538721118758868010871582935873446118013388925219089610578864311649554303933341418673563868954462998448387221890647575309139297411274917989860265640685731840 239071081224143305488957166158013409103239598018262863338779495190519628996944261860766487265543906922147719584197903429168824806759741258544639490952158195880888978967531682555929477204957669229457965737045746340940191583381485093615221769862641005650029253555248199756660598406526676012906074535575816528174735646018089415565809921305559957504) (cond (Nat.ble k 10) 489378619942776569365876757284650741914598413767684505328209660304513933098291142705688886087443459728786775948572472256466630696305312173995534600399223328339201757505742781609523390104802816426108791728777185908375435247421531459681319351539082739769376152665401123805291302741869448856651571900310275838619746512920710323498956898040949292138496 1002247413642806386229778738695466628040881172416444474360897124632965957026413974851026442479079100251951588890705539730642923482540543153835343541284952908003264162704187871260461378887737618377659514114740670386732352413456062563485503557081512615496725604339084465022609783444322570264076110849358684378781041473285194582564651146959452163427794944)) (cond (Nat.ble k 13) (cond (Nat.ble k 12) 9194612224277620653458086418259865237856048402484835220454462424003242722077195553843678742516461178686310669024406931494087928148139024045332623416960746190470184289568284022448558936988135243739207653451895901733124136762845349875187647653241376252225346465796619434089516589451396238537400027379463247983058603082254939281212947252193706245499286449520632101721680695379362298388316662566844901685930947641688882600320178602893652491405000153709865336832 2193236775898616934961046755985691828106136245672802234944698959237415920024853198315664316495583736707595378642878409798743964471364750629379299011021372357529624690849188900681905289736882449028694727384777942561740223808393315959275907528735430048467238751684535078455227981485424327444200094162258888757940129758929144069524507913285442018673298917310841014852587761314319470127766200056817603839649984199591491026431136720618531634514324375994368) (cond (Nat.ble k 14) 18830565835320567098282160984625927908087322981806899682400884704440655080968407097474174335172155943536968853640595444849863958328252520401191176906119870990454142927078153472625018505059204406864039175395868476067082094728267925735910481006735798730170782398413333022047483571307478688668979156386621831357885337898185453268867673168555977326385869542293985640901836201463860489651905069021179558032028622809162925878253309467977426466410125308334307756998656 4489556750658210153684494533817828109096316146663063846202022649686035876636339097710934068161356020629242484512353160316129580572171399791906803338428852664103481720035132721703697780399517373454206467244438019200696229338320524201178762874984084319903210986556305248818074518463072666250714406871633656320175968568325946747431621832332333202948397521996690966196645980521768641930602296921468601969834148562736885318252543155747055317506425898376626176)))) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 13589620847547552968048946740828803858824620654115121824258327719831916312764800849241539108251147547738470479844961795824848452713946045947605213826261667379728087344992974729370513912143243010524420239555525482442571190695357274931063851889929251784914106870524398327082493656413222133069550355285548038426922205764249932976359425 1002737031333887385916350221286461071471484341495101698220044971190726195791529401276372990627232204408784903016057934965038605582816146918780808219148669437706266873066223767673626285232882081941923059571050809618734231485212988112001096226178563075001442854162320274151139023863471738195954236914112443680135493133048437341152239319902696442366525440) (cond (Nat.ble k 2) 4491749986911200250327087686848513834617100988420108073629297272423287031911857973489571824401909061831079742576008042333653820205492701533540075725275803082870756163888691577526585123135066824527443686012938022008736981799070566563944968850604962378627074601488044355790920770671698869900553541143391463071223506408966830132547429632866573400839787973892012328809146759169385344230738868209636850706464634782247192409321915079354948881889332556516556800 18839760447544845241844139363412081498625145337530679006249913974534734545676744937533995433592580480658197699179957166769354438530904990575299518525643743900715566701622902593937800141790755096295209758840796330853590353386018534147170365066414924989656987742589744287527413537651868947437576585315698192118042832855301475252225867249276184121751988053567893029139136382192550311710641313173140847646969822155710839027146386760520397534096591852471471738716160))) (cond (Nat.ble u 6) (cond (Nat.ble k 7) (cond (Nat.ble k 3) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 677252001495069579760829873673351825058672541726230381712864841190055737634174149363815110332756678798723015873778034338170881 11914343209253689776659339496985501981714143355016301366658268607125369550434348606026374507753791420363017014947210818644458546281056305152) (cond (Nat.ble k 2) 209599342334215299719501444188216613263791864751926197930710501276004084904057855418148728931330591008622782574959876638700898026893211803009867415814144 3687310625130754105827723985769101813890522644727308997091428257891138823066975382375813921276042928727599125135242603214510033057794606985329511139779421977354174464)) (cond (Nat.ble k 5) (cond (Nat.ble k 4) 1141167365033006327281035590899181391647410987409943098426970584919680725343410828108751714168659419590799784235186558958356170852177564531173514343371439827524505977207281488332484622690549760 9802553023017344907433234632240760116269913152551944299707282565152858647419717108170878332677163737894556155753513785293532404799312889171403974354630794545197890195689366748349986007362401296415981568) (cond (Nat.ble k 6) 172448336511239433948509112262313993416548655527907702747456581433736940266269901338550956294380905222566366392650041485910062530851881479234271984374181984062957171744118652771378738526065239158263512584331869552640 3033743218955780527040097423870489292829637757686305581493515732737478449195969569416081331461698914294981201289156292423799620428700138162917454883248596742070693924154923862758695244235957332082329221466776189309415693117030400))) (cond (Nat.ble k 11) (cond (Nat.ble k 9) (cond (Nat.ble k 8) 310332079990594535553328574571013878039707113286791698274041132970427126266230157301552293225283341542742356414677712340391154668523948247189920694271792863392789438397129267747528925329165210821682251652024912377530012990402488901267770280572571467508166482380737930698646987661904739193636919877136346729118904540899519861958685253608662272184902548632362779051472473932431360 5459419686744816652820025517209571399477564558625795253636058596834431839922499531816492247005694072493051485670247206072126196964060928925755151583235181028073646794605369975880892346932425123658937573861251457045628641794860153789278106473457026735155271732774298457744811471754739601913135376553911404917093427524626555971342174742119351663568251264007783004457871342810959081251138437120) (cond (Nat.ble k 10) 46896058013958350488280183074736768277113120851183412019622827390515920982448078465064264624729778941850461854173185237493447185278063446993796562598836989829367061830023908593901719622128223710452471074431528105277595069395126254806351166074983001782682326448503129320496055193491311571712043545791998640372368364544016713859072433854617488904509852848775494961537732710918288528763128292521560506368 825004177427277441556738071600550549709458362494746108790700076087204637562203476904673412207922172873333073652207967530882113309736751011950656117167025351310240416478691890988063405398125329893723996497854810673362996357657059839556280849998121566045561696290926139979304215166967398482101808069177619109836087353378456066436465733170743412319960394118912125902575469133524137795505471755029654161131269678694400)) (cond (Nat.ble k 13) (cond (Nat.ble k 12) 60874563682972474640950945345342568713312889180096592239673013349967422062820590201576241881316035877203557096304981407340946059317089713342068730398491927587456769773764034838843826974177179612769703637752368532110422006260370321550849078208023194076876262717445560553738999851547321942028191408377662076595646563889982347924556120276977663379204227001230244135572059584108885304499070575004836832147369646093476920701346630143574016 522908520292397617626261562477511046451533916764283256840417903066244902018421743219118277855498517382834161072250561419320583296752566052081840519107320130526788087265408033703950009508346200327342003931168386131042226436919964056185964049128772154927260292463718320524996891910627934282509837022196758026324628829091534728211347900244797054842510074754658447195397451440365295676770980100973661996218412074952295410106924287142474406741147648) (cond (Nat.ble k 14) 4491749986911200250266213123165541359976150043074765458019926369284839951391691553322845530690414291871520467193824908827256078583682761481932126756654370165624105587733793936773459046603009999864410906382488603889966674990876281746567096901100264278332134263860102457444528105679765114464509499199581329134051795643783667694623108002863460344948739228603804013778205007315922919696666889189939020869579196917245295929307990385495446645250614007542317056 18839760447544844718935619071014463872363582859194628377288719768694734174238604576762982232650573943177820291032413551911623639233423545901415197871697143169521772589393136896653487408755394425354201465487634240666214312106475889095595832479942129667259317230327329455456090384024449403692777628675792650255197809752225802925125765731259284184167820960002314770778433812305005229990415754607589373029943011033652727824138350694834496595947178582695738603470848)))) (cond (Nat.ble k 1) (cond (Nat.ble k 0) 772480509996758283282300875003512588625197170709353275177813938631435568800290962491224191924041269773852346242421911546711044933951860860101429917340711817701650150166428178955394429233388245497610082847978955234033698479518976476816534771145327319300401912377101645196022903113444896555399551673783590535441263101953 1002737031333887385929939842134007851959023291477647219777994588332252692418617019642929729126058373822457641833346591288585152021391334862259414249951068772608938135031625333623437031866057355021143407055015097234829418336523015984360819437918686316234027187075772709401281985406676836121124353468880469790301930043437429980027487742076410934079782912) (cond (Nat.ble k 2) 522908520353272181309234037118461991796876485477596151479934182051044900268405277027063596109210331767985157698799507048331444987082961057399124113144138643689460401445642522665313542934571476289625914735346547312521258396523377529389568148950529659381247119025340020052713614697402129296615310181457725151611534200842072771385815682003546305869321794448101303361134222869044406041161950934950876161904627238734661014719242170291049555193495552 18839764939294831630135869337227587037904942836169675629481502126235855489029594798347068654759127855503663421049367974792239073385218147736556064982758411777394536428240422793168976222733355566048491351713006054165697626776453020696478532488006246205051217419134686394324650303232619566422831788467110038894195722621082732607521798954633045602509706889809561051829670743238006119961762674867603016121869593669469459369711557347774462169803303450754473061777408)))))

noncomputable def adjB (i : Nat) : Nat :=
  (cond (Nat.ble i 69) (cond (Nat.ble i 34) (cond (Nat.ble i 17) (cond (Nat.ble i 8) (cond (Nat.ble i 4) (cond (Nat.ble i 2) (cond (Nat.ble i 1) (cond (Nat.ble i 0) 59447801926650969092348690828995405999731516218887357560740786779072358269591956066162551813963370307975664741506399570535225503417231322969887676426539483100792453214465072253219429772956797519219098174708328937858904856247699549037343515649634604533963859291536833464464428542866602758266390905484740357305495114269269934605178386078091834164407060369150919144596646309124310913534171082380833711028942908005021411344901543561216 59447801926650969092348690828995405999731516218887357560740786779072358269591956066162551813963370307975664741506399570535225503417231322972382476218651261287199250836976635652350766306100991681479394180708258390597230355662006951565243207406230015479478953627626957160452867164051044805261786770370877560137782611930350794394875189740065789171631004759962038469128444000501106377281468011997172270761449201506563609335360879853569) 1045817040706544362625551347529613613544987827252440854038980658239795169105472784461251133706284679660246178764099023672288357763990022960523675530579518331771619133937315168558528629479979296139915236616742498207708196869383515380163918919275643146295642946597978760602679724812427882151634364655877023364700592697421391977400447184122542534262114853049117032723459691703342235653213955201063980335856553788372003531376916373912749536547180548) (cond (Nat.ble i 3) 1045817040706544362625551347529613613544987827252440854038980658239795169105472784461251133706284679660246178764099023672288357763990022960523675530579518332989783094929394361139972785033054595262371827362174379862025617352456382430379863429180076716516335932041395639590684842182645429714208259801840007140851487040894994401164103203461897558225006503519470934171931120368480944396307928886382688862045955493577045595235806565349209065035667459 1045817040706544362625551347529613613544987827252440854038980658239795169105472784461251133706284679660246178764099023672288357763990022960523675530579518332989783094929394361139972785033054595262371827362174379862028651095675338038458567015364513257300053307485088528623522830007680160706822795634315822202411847404233681221548036929519304528612220732141593252220853226348287504638248215663094066031120810189424394077179453465716201164659234820)) (cond (Nat.ble i 6) (cond (Nat.ble i 5) 8983499973822400500715020227978492062271993542064100510594940174371947907540593819937197354231376583437687053460141876616941656882198682147817584503754624526096605393790799068375935483785232689873607760566933302371911691533461328273405317975655975864796310237369391063826682388925316740375432259567337413109450287281889844493779726896701368256184804054301216579931926287995405472290520892787709803742206995145198716585322665587427878344301139002472273923 8983499973822400500715020227978492062271993542064100557490998182870878709075960241853940114134926035143534514457174013496804042495845307289582677417041319370864387075142714852567993882303926875162316732771228139249224375138040548052827831100754947383517063184694520548207151435494520101445229258530777128043480000701149846655473487794230779999138874044980442294550222749779216405928865999795537851215485939305176934637428254794814782231756626765929259010) (cond (Nat.ble i 7) 8983499973822400500715020227978492062272818546241527788036496906984128771345486625479666583130595884036209699471908826457787733459974764398191385760914585487933415015267214110132759260357646906717064374350717001773150608519530079481001932969029091741719351749524072330451638321218263416660108745244066271501132856413187493557900396110988385906205164340335180378770030386542826033778472346071937284702660092042307165979994594673997312097359626252423536643 8983499975391126061653087615534255463290014408364897388651789087165671584764706665470864471692056918772338207534423713849151218770362599430453659958545484067982637696299498008072166860848276661596361876545133019002942522836785043610748372677270524873884368929004142049774412737913812046618224080212519220128318778985573618165727152336775383416824197152234294624051652895001566957597623392136698538704639159589196108566276693051904497126444297145699799043))) (cond (Nat.ble i 13) (cond (Nat.ble i 11) (cond (Nat.ble i 10) (cond (Nat.ble i 9) 37679529878589664306088779441844361969748591891591681677452897594695885636835399711112967132784757442948434298355182830473982133567010331834706603927405338783916169332354813980751162116913271732517646481656129465612659185571138916470453323661601946253860893634803644998898806272147891411986759731910373976459129455932843264325749568889381756419369583123308896413757756076752557151766949844479106965810046935218304380456630178624483372113127191405864869179691010 37679529878589664828997299673367415913037679728151782783644245645666253297156710537684855801239078599246121952277458331992107328614014654850308493339025331548666975097606214109047321794864535662703621151158502818777483503969821409760311228471143996179454621212726721718135904658989949219538091088799308407421644536101409882272716321385269920740735135443559009451055293375560669364956569647097470123937057644476795018179401457414316531762818072004622544969668610) 13475249961779417791626903121073535260788653404988128929907432199610093633090153316775288259163352932788360157345414461604156735934724777615633220663118013714499423154724667818572297066328780807505501881722736209707172693350936519403468372399952433101762533212671582282792079220140170618750890358388135117948903816674435071471195750762456807647178265437811550459236536289982617025046392209382380464556022453462957512942788270774262737419838713239535884290) (cond (Nat.ble i 12) 18839769431044819587153160431704461780357483671697990290652191656200564499492286275224745685093302416116461207872103703501176416134080896943431331572791049633165321464710703887527369207593414151125009106578609580913820129312494249155833489381217628519428140660726278266935915731575563864098281915056651838808986624604246833576529542303902043777515123189528523978524879792372002943837264614053150065240812568601335317028024106678660211079266927740955708973127683 37679534370339651217289029647182921452317477226790779406875786901309365741578758863131507105662866070542135968299408142982855083619531819212486678518586036121196621614394166115845283081101955359386123070622340210457227656930370565600366467571015166593169157818616730342734665050745249468642403766376861763114111490661108692211265031929177042936584366128040935532223850869139816003237398292674997140213750643911962207352362136708058062628767404966289018747621379)) (cond (Nat.ble i 15) (cond (Nat.ble i 14) 124610291306846578784055748177035781759162119104555302225643972594485987959100169759393457873499755028158974756184536379565665800872897008383537724396553842810898528581964261102831488695784021111014116928796486606409128170481212955661857833754987074890934890382384644397103235122163040309252598804695541353468197351890917840563104664044017432044904644422974856537980654817651790066248075569326950787314548551205003976243499714655729747969 124610291306846578784055748177035781759162119104555302225643972594485987959100169759393457873499755028158974756184536379565665800872897008383537724396553842810898528581964261102831488695784021111014116928796483572666632515448308353167211733379980706800525959119385085790760326006094969101154806157416537537605566876270865252973368861437803277158818386315130817874620401119915491864778888327991723725187010918529135259163915606975246761984) (cond (Nat.ble i 16) 124610291306846578784055748177035781759162119104555302225643972594485987959100169759393457873499755028158974756184536379565665800872897008383537726891353634922676714988761883614394887827120554255208279189092492606338580908806712369969260361654678831486345835897478980487226931110601661493694645800103320582814653196703073346071370204071133329147974248233054812138341461162108104909245063549444817204941777449375345816928440103260976578561 124610291306846578784055748177035781759162119104555302225643972594485987959100169759393457873499755028158974756184536379565665800872897008383537726891353634922676714988761883614394887827120554255208279189092489572596085253773807767474614261279672463395936904634479421880887709305158720830103338542582871806055216042986476959259455336644771912371262446809385140961658175558777315952031369954937097610742711464518367622148247639443713818625)))) (cond (Nat.ble i 26) (cond (Nat.ble i 22) (cond (Nat.ble i 20) (cond (Nat.ble i 19) (cond (Nat.ble i 18) 1046072242461391686073119907311966512814515080687508257339782216746318200560883554349530292515477021535415829730950798908699752730963848353482187427780691393763929174058096655208612771751591202572846855412942599897603962236352275609977660900777540495652919645810927597808079130526620347437567693375342298367877171327997574595473807664076574841342251662825847379875084718521435393125693707234641293999750698940080362983155612908575880099569602562 1046072242461391686073119907311966512814515080687508257339782216746318200560883554349530292515477021535415829730950798908699752730963848353482187427780691394982093135050175847790056927304666501695303446158374481551921382719425142660193605410691776618895488808796744705101043972422208626761046121833602621610753953733971213402064931187984341889031040049980650997429054736537251060687783516614541708771258219755953811143873236593612417040159610882) 1046072242461391686073119907311966512814515080687508257339782216746318200560883554349530292515477021535415829730950798908699752730963848353482187427780691394982093135050175847790056927304666501695303446158374481551924416461920797693098207905347679546926015410933991335419315550465082571782259060231513175843522742530849079248449084420147235102664460905733708019723740195209148177091978397452133191093111505882290324595308015600544125720415180802) (cond (Nat.ble i 21) 8983499974345053694581493808823981806921301820961016879041669114910144279203789528360638848324920860608151681894469146429386640169199594710036049544607106938363258305268854388127919501122061622421102983218182124362258321026209660761110501433682581639116052713013019222907724963507569443768719002902273283877851859115613836586653531414986284463206873160319501862615299068640711522967791616457286467518587928077173228007447047549593943515194929976845537282 8983499974345053694581493808823981806921301820961016879041669120369563965948295849100673770998938931511145226642224692952158445305357393499565154234833123786755778505095056716832383216833580874141640754304809759350249428405584662502364387301003698212265113833868237100031053498769619916469181993218575670999045563161521426326983001703417237793353314329039180304985737485149918797067039479920585709707985437588085929916037859754040084628237416073059635202)) (cond (Nat.ble i 24) (cond (Nat.ble i 23) 8983499974345053694581493808823981806921301820961016925937727128868494767483662271017416530902488383216992687639256829832020830919004018641330247148119818631523560186446972501024441615352275059430349726509104596227562112010163882282510201001276770822514400393946557357717968804053389687321139778153416983367640537409573000055137583574946430030201898076472199392473099242687966378013294030766159163120384276595285716537654283991935856409128187255884617730 8983499974345053694581493808823981806922126825138444156483225852981744829753188654643142999898158232109667872653991642793004521883133475749938955491993084748592588126571471758589206993405995090985097368088593458751488345391653413709961002294376814089188155346022918366656009431062566592753858478895304529390728132292819075391103670917704255443373674615073144103823841583697339358554990933204813190668438534485194379310709788840609518381295903323010897922) (cond (Nat.ble i 25) 8983499974868217541421534852196545025771697401853501003013873370287590316308576071892803320968333315355289526276985728281187679727155418735166103877340898606300057213951716376783973567350316949018019271106704423999798081955832081420549674343948793665989984186243962196181557691348706523394263958610027028990934288321208272925550085884051198617319292267561807000256846505417079467514186387772994727609258136388233953673988513730120246811204701678240534530 8983499975391126061653057906139834113608257502959692351064843737947911627135147960561257642124631003009211801778503853476234684050171020624577723870105649412065308614080012536461924831280502923687521644459869248318196764449121939324635915818700286302039373650210008521261953490441691444968992107069587946636537594110363668111585153074372783675745019445373546039284971144904162771020790420527680842337737259005717629089786149789340855258780706773846200322))) (cond (Nat.ble i 30) (cond (Nat.ble i 28) (cond (Nat.ble i 27) 37679529878589664306088779441814652575327242209834776272247860007750536419075442081554262223177927875522518535228777074554121760650475611643127798051469250344081513415025731761265690506671242164743908572815897380348888500825380528810382780044800293036479097930031463831465066094165603710328977187915975166635530229395564338372038730619296812999175041430979428315936719240708001992993743089506365282457819545756060517281770403980734990419256510818648695515385858 37679529878589664828997299673337706518616330046394877378439208058720904079396752908126150891632249031820206189151052576072246955697479934658729687463089243108832319180277131889561850184622506094929883242318270733513712819224063022097206942358687310057470330861854165544334074072076398518321702201895793529526837211771483665400846411231696832610108576609676604826844241338661420226579910290389218045663162584303076998840678266563769810151891169090900544911839234) (cond (Nat.ble i 29) 13475249961779417791626873411679113911106896499582923892320486850392333675460594611865681429595927017025233751589494601231240201214533198809757284574678179058582094072505182346962055036761007069596661649637472439022426934963273415118079216116556295621446071546630639527586066231382616426883819171216605441891687892628016692983514572474053988399993601487704595247338919835639449485777468681611108174128240447726700602035808562542207963445610406287050283010 18839769431044819587153160431674752385936133989941084885447154069255215281732328645666040775486472848690545444745697947581316043217546176751852525696854961193330665547381621668041897597351384583351271197738377495650049444566735861492729203268760769949189568815730999472802387219116316391977680265824678695877713132823061958366579488161902781374915382110350817117776295025690252846433078037220178456223116201699434733549544630188116948515625060077365337119528962)) (cond (Nat.ble i 32) (cond (Nat.ble i 31) 37679534370339651217289029647153212057896127545033874001670749314364016523818801233572802196056036503116220205173002387062994710702997099020907872642649947681361965697065083896359811470859925791612385161782108125193456972184612177940295923954213513375787362113844549175300924872762961766984621222382462953290512264123829766257554193659092099516389824435711467434402814033095260844464191537702255456861523254449718344177502362064309680934896724379072845083316227 56519290326134509025024398451954552764718350428078459304194011063132381413217454418644231105861079755879748624684948745149709522680342061239561588582220334196513572662352633059219362106156273613956586762858835983371067394324413076156576267371403709038179906365937239764286467403328042491353678043639640335893172842031612634480853192883755236126665283305430795546752344789694456797950647491732572310495693637976599215101677403229262847754584549542278648943349763) (cond (Nat.ble i 33) 37679520895089689437871238142028927744730624348752109874450305913276303852194539277394467139531007756712363089910441793074255006453035093234235734382453145579351938658940646319058253758795445733080663535726867010716390926868284358598029672891198144480655345464243096708556591223370835870493611492033629991675657420974143995095773577320541508859705128656122595127151482019604137011010269321233741586495622521810408935739070090212283367294343843458809968436711426 37679520895089689437871238142028927744730624348752109874450305913276303852194539277394467139531007756712363092917673651693869107181590867227245678877237830245592028572538175782713457459370085430106279584188898810400576768178223079800983793623353931830331257476298311681551771439777584777492175669673968044742862432489015329581983390258277407045974069908579837447098292866982674082510132538334437830338996996573586443224713486865610066082204798822952210760990720))))) (cond (Nat.ble i 52) (cond (Nat.ble i 43) (cond (Nat.ble i 39) (cond (Nat.ble i 37) (cond (Nat.ble i 36) (cond (Nat.ble i 35) 37679520895089689437871238142028927744730624348752109874450305913276303852194539277394467139531007756712363090912199589142771318362701678127462103469352840649189695900751492271399750969532945703692769583364032632357214883653643790890571567277434648194456137409671268253479876399906908015297994915282967953888163525061972150284464623330871252737704630518751661142760757411853234010563785469704013897524299727027151099301156524908953573176334976721732605782790146 37679520895089689437871238142028927744730624348752109874450305913276303852194539277394467139531007756712363090912199828213795543518517429360537073839433529722667389213833912278819285352515476589743715541508102173824992721437841876819743955502787919080655630711389820247602915747073022067379636477892053017149216370754230955628604940095342944323454525748108244898110208357251863616331986877363331468405108728948445216405182571661208267293450480647800380595376130) 37679520895089689437871238142028927744730624348752109874450305913276303852194539277394467139531007756712363091915915855625352795271924282334019309790338135175754271330724833812415887478366986080427506420077302729770017871798721697185021486711512224849508159453540065710273822815439300466761352543943928385365394975651194317282120643679585544502774586173784796263227213813313430557947558268218204872853231607017683116349108732318382459385217890109153380122230784) (cond (Nat.ble i 38) 37679520895089689437871238142028927744730624348752109874450305913276303852194539277394467139531007756712363092917673890648216404932337144272201287089304709178431061186293748785077330571682669788748260013068959521992819986555688955571478338555750066510856166138093750385198783762121428945613208045264054571729344805148477288575479934334561004642642029130434660713391554565431872747661913830423685686740485428710037651226603640246562418928988008146976704196247552 37679529878589663260271738674455174082893158965028981210197860549720262057171483734399505878180486118131268331968715515148116032828451796815273964973706526500352256091657269055409839365365311045018243385026191221182694488459317014598857227932744747248937285409831488300092791747113149573140721819458474033760390910687123249984405781387932947706778013560450771385065974811020459778152450732014547159030260293462437052481036680132302141960711026909630989032488961)) (cond (Nat.ble i 41) (cond (Nat.ble i 40) 37679529878589663260271738674455174082893158965028981210197860549720262057171483734399505878180486118131268332970473550170979642488864658753455942272673100503029045947226184028071282458680994753338996978017848013405496603216284272985314079776982588910285292104187725996893930236195506356952301842462021355898329545996355917534270822096610362560067755858836327867918939160153524735302788714551966293476129394378091357249908775069436785344567736000958876893577217 37679529878589663260271738674455174082893158965028981210197860549720262057171483734399505878180486118131268331968715754102463330579198073860229573185773405433191288705412842057773712477677895403660223813906251932774937706836782890369351772865141054377798705311060875511710899018417403962636246508164816000550141927049184406597511686863997332797288210934020254347190258930526710372051593187058620051987728042729022575045645689949682544720678516092879495348879361) (cond (Nat.ble i 42) 37679529878589663260271738674455174082893158965028981210197860549720262057171483734399505878180486118131268332970473789125326940239610935798411550484739979435868078560981757030435155570993579111980977406897908724997739821593750148758842367928334504117850298180051100970353235408792421474326089830832362554398083082536892668981849028411325185207044174721400757491360715217332377272625447798725640609378048225774347803571253370065759573189448631951122070732013569 37679520895089690483688278787669017278714683712852923236384191285415093157307646847439543085203943714856784272899901335196728823536385725312960495393860507928750610541552519017568727284101982147416879681932723323015651431230290308965939974591747389298623770766123969970804536887725473547422545145305251852440766497592787194159948011874697030920294737765695682516167817348403636659720259988755398838258163533686823708302535068856677356873564326722054313037793280))) (cond (Nat.ble i 48) (cond (Nat.ble i 46) (cond (Nat.ble i 45) (cond (Nat.ble i 44) 37679520895089690483688278787669017278714683712852923236384191285415098616727333591945863825238866388874855176895204117975138955968603723408941262221931772157444248789641633816432499081881381567256884995462151201866088533978364946727398568413171673455189442128272388254138148264182396002891283125561843701378156376363645269683086296873629325376850799536624140746595860252590697774815930027773166454752845068538176125887558531227053138353696548691074304379455488 37679520895089690483688278787669017278714683712852923236384238181473107115658135127312285741981626292424306881740907318938759523921322752162340034900124990374301336315609971979886752300857488154828141566984228203073775769479665514373235557850976213805729864151464914873391615983456461189773471490844089746895788545483203401855434979861174769379826978226523033942201244170906443746904239473486218477998517504849342977472111793007846041257821024802023157803255808) 37679520895089690483688278787669017278714683713677927413811468726971831228908197396838669367708095288094155775417850368696436094565426578229979120807799908250244243240206827077047452958938549916868926714723526574785440408162866154249223837869315923741222229038307164377868359174625475392368642203356392021418337326147952314717058860496724118163255123022786862053895556055397429362165615954953025069847984398357443774053096119842914466965474105896273120057100288) (cond (Nat.ble i 47) 8983499974868217541299874882026944618511931920493831587087419313300859747791279240780032822044505663164511882585524714329300219662822821576672104022677831012686913633066376457839003182520529913473414038704967192682303860460304703619974376129771622385897560055023888808179893737755100945998152024817561279616947782703517006718185422328734090829743596087060076559524095746826764510168493007364016878869861681276284508449531708184149640072195583395669999616 8983499975391126061531397935970233706348492021600022935138389680961181058617851129448487143200803350818434158326113863749503039737071498436453804704516059511765247453202092151899936977336766834101060481599599794838486741039523733913009271450583415606777201683737248945913901909614733918913962733686654303036323218356338731474999447756527161072066517273687750309279249218335790055460320781028891988124023586382667036557932982554977585014586366837141798912)) (cond (Nat.ble i 50) (cond (Nat.ble i 49) 13475249961779417791505213441509513503847131018223254476394032793405603106943297780752910930672099364835457865933173127816418223486326902990720265104158426915523843756361439498618725490206438930504762353276387218754070389331650331117042640799211516627925991964215014396071247766914306524891093636565938091652923749925601085094350852335103348723753838568980866168210070238029233589135044048558505981533211748438472467333363661785432023938612965488929538048 18839769431044819587153160310014782216335726730175603525777738142801158295001760128369209662715973924862893254969812530330866853551384199778631677029916179747056215802213725531718583637004368914834078063983150676032607013994388315798817591180839298664711160125903581804491068357910224690315829614181704454742468667831049119617301169777140879895760889767781907209981926623869487258159423180019286313809918132353517934220262620346854503347022047894702884864917504) (cond (Nat.ble i 51) 37688715507313967058524820838679046654620613483810423054623524131819680133999954759360164517482410959791216837971176908875732658904658263095988075087726650479535542795121384701001783213531226435109179736128529716959356119883172704353340029408700997119459097462234365558050729652441516531505284701724434772253683298362320049283308288079694938288043981611303292582252614062616496848470046776064423822575421073415519041931428796756293081058753686095771957393889283 37679520897282926213769979687221833545368449263514074465075871904340375850515293483831174037055558815108114264009747880587116980775254088543307493093688988744366444968361441107828523555276143589602322977503772548442400938308150082811858157720323663271942302164235807690301175214307293116752171629141255403167959128517177936017299428454979777152928351749268222707931736588016399364028354673186308770889103035047860941676025220288379592538976441314900818622681090)))) (cond (Nat.ble i 61) (cond (Nat.ble i 57) (cond (Nat.ble i 55) (cond (Nat.ble i 54) (cond (Nat.ble i 53) 56510086730410256536153523736886714697470080417214837901803954373836331972246284661280495173912050442149499382947732630841991467946845168727843393837742176213192849353473713499788790353443104496990514039741143388764224188798660973202835129784202947728968569880775161088591022108357389002155467677463601773440505932397361241113093087974255438094043351259862247055279585120932605272913399961799569042149040296756068983448211884149445748185297780618563939741992961 37679525384646440096081516436755320607210866531724084882466915871418326577313754200145418549673962659968551158549621698345287825748173220498052008838425643651591370529877280062296493552081680489643848318551742157135161294766622385787448849956230023982882107385572814622848787355124428776559154771791386813716276914675144368084515371490333817757835112071706935251538718307357419421572513567037371998744163932521388224734449145618269745878038601401423777079754752) 37688715507313967058524820838679046654620613483810423054623524131819680133999954759360164517482410959791216838972934944015273195970140599222289414544707034622850993350014650660762814807251257291772231741909764880067957914452730222575054312020290771719459382709381089097097054176143702728391309683895547172596697741657017251261100547661174470295592600882353762500473231025807539279424277655225919298975663025059908495090073349733570162167338023893118506332327938) (cond (Nat.ble i 56) 37679520897282926213769979687221833545368449263514074465075871904340375850515293483831174037055558815108114265011505915726657517840736424669608832550669372887681895523254707067589555148996174446265374983285007711551002732877707601033572440331913437871942587411382531229347499738009479313638196614999678428641518078297264896550130791229781212616677748841253872478890462925664125969350072229315898652798589242185897222342137701737304492538083078503891230781345794 56510086730410256536153523736886714697470080417214837901803954373836331972246284661280495173912050442149499382947732869796338765697591445772799002049809055146031881967229286502152663465755688855632494468621204100356467407176126848973329674716599082409493478542570599792238034430701233170276500049366377675296443798571433441551550528857217132234510532660781890468834737444925119763697694576920722493041284473398873363942634109058750282141558690550944569957023744)) (cond (Nat.ble i 59) (cond (Nat.ble i 58) 37679525384646440096081516436755320607210866531724084882466915871418326577313754200145418549673962659968551158549621937299635123498919497543007617050492522584430403143632853064660366664394264848285828747431802868727404513144088261557943394888626158663407016047368253326495799677468272944680187147381473340702759287334606327078011915566617415354503071293561758517831980005806618086724294859126619855145652364657839432736339298999222098724821810725448270515011584 56510095713910230358809101413928425438549041729188780162125998689228320438941449338396711668763411949947395994801163456547688181439113676870575458111737192035550611714580274860040384058107710959260735945946522670452608603439114157974066444488634888444712308313454998163293638815398430317558548617750250997737935946208083648070758071959817960860550929486417482462252137780307509375368359420445933494509555787636141105563669682078707437571074784424953032715796480) (cond (Nat.ble i 60) 56510095713910230358809101413928425438549041729188780162125998689228320438941449338396711668763411949947395994801163695502035479189859953915531066323804070968389644328335847862404257170420295317902716374826583382044851821816580033744560989421031195573573728214684385374911746086702684707054073306456592964527686962570144804683863977435882345951061126859986965424376421899813759969267501875490006387467023536902726628128278691896087840331042273608201539032186880 37679534368146413918737094113797031348289827843698027142788960186810315044008918877261635044525324167766447770403052763005331836991188005685739681324487538406788165504739414424911960369058871310556050653637182150415788927784541446332208452812013879906190851903918579692886886777162613514295748225819108997417993777323742981301303415037635021340942186323497472167379779995382483003153601207157443493074457789514663390570096654024456725839305391603124490899292160))) (cond (Nat.ble i 65) (cond (Nat.ble i 63) (cond (Nat.ble i 62) 56510086730410258104623633638768526032291751343968101815701444436584694235892112352615746583852516425956101199998180583509466340512060792115578373305635511583936329622475574134146880312510628459923414239274142077230403728347722634568718053861247201202480251155384786706889316711479057340350827579944351392220304825511669830766987009034458823888889700232242094279077531779387115908562524592844699852883183204599845142281685708652346300967572233345728871552516096 37679525384646441664551626338637131942032537458477348796364405934166694300379268635986990699649351317793223878593614398768309221085193980043585777835423669248351699191399340522856912215612920164096000238622511932228975822306791426528333516010460719951611453337777173849555732388020891091371397156895912720200060363548417820523227390087815941325570857679300556108338476492337233156970439351862884017594978809017809093782919453035013939487197457451429239378149376) (cond (Nat.ble i 64) 56510086730410258104623633638768526032291751343968101815701491332642708194242600632488489240630199003523623808839186567251497040896997818964957912811899994029487055396533027096464905329266134467334676124325646957288528066597097839976013637120476025709586344540725731609476395807210044982701753925483189286675326873402086038462473977020936562348421940693069445705110958601889922995746504077575519492623537175762364411451262432803514985351828931425697716317978624 37679525384646441664551626338637131942032537459302352973791683375723426912560132440879796242118580217012524477116260649489606359682016834864623636421291805341151693641964533783471866092670088513708041957883887305148327696491292634050158785466604970237644240247811949973285943298463970480848756234690461040240241313332724865557199953710910734111975181165463277415638172295143964744320125279042742632690118138837076741948457041650875268098975014656628055055794176)) (cond (Nat.ble i 67) (cond (Nat.ble i 66) 9203595724252488870999386263432497761124878577499923847003962897967325821867357274379549168508938258433712054501236536291045324343343931196915776256480818066502004093200358837778651051675029788999963884062513166010811759478806017217740910119023722535873183701283228646989447791826241183617952999547491948771957165010561989719867152581682410368537839059524376378914116928894886799619296050137418011606639745926832093357730205888465302462073948985222458507264 8985693212167024678466329273331798048494841252440490699786389030702658516908317277737195977949873018792015347709765800562241943492394118223193838811847648209942584656893960678670747856114468117874761678697813879948583138677765593774031283739800612805463625802080134533396499660633981836237305302553825562867488435054756334550770742160938774032891524237227120444826540323479982757754308572865828833109112526548623924143858642472384036567024473613566738432) (cond (Nat.ble i 68) 9208087474239400071249591601991980330010213776597653269893269511447430565226509292919522046617565852135383000484584184704532442347167435278329824417562298662404841023323653900819430773982715698016995232377084586036883526007677362845237978383693162430115212133192419772577339145855400389196845941159240325583993140977784073798243318011688779626431849302006297168522802903386089268698262601178612500709303095993994281316614037842066584845940366367315718045696 18839769433238056363051777244946119577900068876524834366245502790800508036479218418835357951424808673932561228551001913982803666290287955101251463769950287078644913979550929223587110407815247692535361837684347774246692124090785954040677452202851587881908358812327700147376655840507975709563746937524273321913728498996265818034904245548435284307373850592788870749352062171160592402352125474007078150746763117442458100177150206272514420753473600332809661289857024)))))) (cond (Nat.ble i 104) (cond (Nat.ble i 87) (cond (Nat.ble i 78) (cond (Nat.ble i 74) (cond (Nat.ble i 72) (cond (Nat.ble i 71) (cond (Nat.ble i 70) 1070393741163148214587803997175521684864865665971160112327379284843911770356536636225410911680835015663449812562119045315586653927386184048214141472483827541702845594072136910281359483322851702400146685547305463823766462556006637441394499917318808986150191703797108680023586228416112206932978176714515482130007076798893641120474176814371783567984608208099918488513719510435489241660061226106267956532583589763230288689324251297254276595953600301057 1070393741163148214587803997175521684864865665971160112327379284843911770356536636225410911680835015663449812562119045315586653927386184048214141472483827541702845594072136910281359483322851702400146685547305463823766462556006637441394499917318808986150191703797108680023586228416112206932978176714515482130018991142102894132998834658799189318314920443229033085099855075224730723472719849572469480765404526564518957854988299636397018994099510839296) 1070393741163148214587803997175520860263325709422546003876305855545360263312656277912138632614728941646238916368666069337680575186734101178759661884072451712402709240797301774631059448681576551977453942084881386517844624064449228780317995934334415135744253960834876813959942123746360279062715594494021050549225218568103531262711175633857730663479754126334245923667096631830510813788656316047755747204613687353254637824996662613105506061029824528384) (cond (Nat.ble i 73) 1070393741163148214587803997175520860263325709422546003876305855545360263312656277912138632614728941646238916368666069337680575186734101178759661884072451712402709240797301774631059448681576551977453942084881386517844624064449228780317995934334415135744253960834876813959942123746363966373340725038527535938995687950415977597139289679062957348989919099572734976937406564106429263695720448758212765084262131622471778638479601474547640103038955292672 2192167427719168128271086865985627861519637223744329710985768289857453940873460806476784467943950946528748587080202452840366057714433693810630278650455404674539597163799566260020627679813636982944517459462393563649057608635062112714497467355912892404921346409923147372850641330005164267820004482462561349883252089620716654244519381539497134963486872280742868891650007091385466765117864436452714091061011429522949836287502546587176652960697538058391554)) (cond (Nat.ble i 76) (cond (Nat.ble i 75) 2192167427719168128271086865985627861519637223744329710985768289857453940873460806476784467943950946528748587080202452840366057714433693810630278650455404674539597163799566260020627679813636982944517459462393563649057608635062112714497467355912892414723899431799324915250869634964888793190736243367094662180591556346604716744555764366964639531898896006639605576099723196884056115794823255448549785642717674841068946955908643445910146560774950159912963 2192167427719168128271086865985627861519234586273647779595500709456376967981105813146908648362333536802973318755747738849512354452542535464265748549280753641900903380229188671690766994825440529008739368426180589788917458690158535901510919861571876574058600832601622242634873427214852547572909925082202264746910601054051432172528985069254251152331016236977617143523591633217011038435622374137985186803561580921133047895240795681850024975388736661491714) (cond (Nat.ble i 77) 2192167427719168128271086865985627861519234586273647779595500709456376967981105813146908648362333536802973318755747738849512354452542535464265748549280753641900903380229188671690766994825440529008739368426180589788917458693192279120466527940275462758495141616318997686327762460052840372607640917696738097222725662614411795511215805453187977209737986624191845765645909682139117018242182616078271963514938749995987743742589277625496925342380836285059075 13473056723957957460350506632612977492405276412160032918671698135034981712221045971814618090068723578480609845435948769411049465036343869007544498721704420071516342901792563549327561928341631704032094431500818524113745603523315400318538538016121418199595172717466339126509417142716696173104656677013875960279005926078113618398549006957155863140406903900238569875549961942045313056897222203964499196085473350885888908370448679456813454834295115236916596738))) (cond (Nat.ble i 83) (cond (Nat.ble i 81) (cond (Nat.ble i 80) (cond (Nat.ble i 79) 13473056723957957460350506632612977492405276412160032918671698140494401398965552292554653012742741649383603390183704315933821270172501667797073603411930436919908863101618765878032025644053150955752632202587446159101736710902690402060515724458616635864272767451074747776939191936693313055587280453301579944834764890952812779705339298219586596964447858825712041690789465654308756978304379511265543844213990755244023178848550326691768463840772884752498692099 13473056723957957460350506632612977492406101013699989514181864605526181185797552743103792365822379332572400260927146811060676493047015858889101040138989223230713034028093446581208440367359132820589077739157737054783683606084496829208226485854279466215450710094409538355448114993790504578256121565097450015683050795352666981141414338230812248206749296208013451850724639719844039066049833054925366786890285987521022290638956545866714947280809526260463046659) 8983499974868217541421534852196545025771697804490971731818434361433976979289318039174987778692621086250360739835683635513692217148572633112845184407671061288664880417953399639692581463706120816466339470162632063133763650362662323891013241026610903176771671398368272054595078737922060458577361258247547902788584183041520220909297139473848340573375146263146785277594811123728614270240348185685417248175995861131895175594161727199445818805283230082121338882) (cond (Nat.ble i 82) 8983499975391126061653057906139834113608257905597163079869404729094298290115889927843442099848918773904283015337201760708739221471588235002256804400435812094430131818081695799370532727636306791135841843515796887452162332855952181795822783076536496904349594475087509152981920795729611789934250192678510417868752749659467187661793027638169706125695387197712317689492001058969934221054861662277848768843594878596600419579470198289175295146294518597095002115 37679529878589664306088779441814652575327242210659377812204502391065379606734104562176786567091061136306649339465096582820679641033302973708328147159795155463650837759669333558022995691513299764541869566783485283712147587976601972758067658589221003987045317005713781809325335093017228979759662179081967856062126728326531547431964360480775224434339651588372759106833608246775642342638217575746625715499400346060739766307711165595959747530422752639421903110410242)) (cond (Nat.ble i 85) (cond (Nat.ble i 84) 37679529878589664828997299673337706518616330047219478918395850442035747267055415388748675235545382292604336993387372084338804836080307296723930036571415148228401643524920733686319155369464563694727844236285858636876971906375284466047925563398763053912639044583636858528562433479859286787310993535970902287024641808495098165378931112976663388755705203908622872144131145545583754555827837378364988873626411055319230404030482444385792907180113633238179578900387842 13475249961779417791626873411679113911106896499582923939193657573958319261468444224154536011500633170510579189879868053749753884932688522029090000574907167089914278581505131271290253879850378585037970771479907274437100481565841333528656929201508119606482659889935058697883554402760215208451081096973267528145941122616885193339215996860789763948330532579557019885773954420938845814761132569899126156410820307850252486351716066099910585126667088948944179202) (cond (Nat.ble i 86) 18839769431044819587153160431674752385936133989941084885447200942425938847717914653515653064341054753396698930091136237954768561731229894907175745029570961422318696879566130667990821925550227672722786639047499338084884859240282464060647614569774430075114645380852955530412330823050746484142871615247390423941396821641552776026651410324148142110471424341795665723994306329790133900066054328793510581986504423399189704322997515606455536727114634569331418381422595 37679534370339651217289029647153212057896127545033874001670843083570408638048165162688282659610856491621284903335304684433359138109846555007367569668106398321342878665876890756971730042379926293753193317200141999280109441096267404043489315637234822322956289393148561523661636228803008297974546337924596941513703826576220785680019686954867935794868412274660266255320834296994244491274460684708300028678202545557089505434615520799771940115538132488922523655737346)))) (cond (Nat.ble i 96) (cond (Nat.ble i 92) (cond (Nat.ble i 90) (cond (Nat.ble i 89) (cond (Nat.ble i 88) 56519290326134509025024398451954552764718350428078459304194104832338773527446818347759711569415899744384813322847251042520073950087191517226021285607676784836494485631164439919831280677676274116097394918276869857457719863236068302262803401550080050889951328291341627119015269168299352021902209502090890392187572502276650944821477758063019217115575888285932530894060380254448134424364369240474127277234040599795444532522653978171523446852282179978634153909295106 59447801923192341204105465863275654147415387687210167598239084288866317167387478355938154013433437028450253014165845887553576759695915000600869699981172285375661982025369978208853502493690259059542195096759076833061818329856354338563716462390320082751039043225817660269747677263528041277345316845739419263655986994397456435746294061551581483274433545953442597538966571559258258954273795006822243542385236581252642430678260292519937) 59447801923192341204105465863275654147415387687210167598239084288866317167387478355938154013433437028450253014165845887553576759695915000600869699981172285375661982025369978208853502493690259059542195093725334337406785425253859692463341456022229673819776043667211317360631609192319943484698037841923556633180366941809866699943687847396695397016325701914779237285268835261056789767032459779760116004752560712535562846570579809533952) (cond (Nat.ble i 91) 59447801923192340379503925906727040038964314257911616091195203930553044888321372281920943117239984052472346935425193804684122280107503624771569563627897450240011681990728703058430809750227834982236273258267519424400741825873369944713310524647357850884975399121147908341877414681307546845764534987508629153798223993216942382841789207469815810709586923074837619111095166649199746744945825104412267891520908992568493660143336516747264 59447801923192340379503925906727040038964314257911616091195203930553044888321372281920943117239984052472346935425193804684122280107503624771569563627897450240011681990728703058430809750227834982236273255233776928745708921270875298612935518279267441953712399562541569120071971740643955538507014538731869716644507396830130467974362846053039098908163253403660935825491835860242533051351317384818068825536052014373713467679519253987328)) (cond (Nat.ble i 94) (cond (Nat.ble i 93) 9194612224278666470498792962622483705928596543319872615192020843420300331187947912673880897293409813283310871581773637222802970400476183928964002439042196341516364466205059453971945530167981236808980175521815840041423805650851363860217130086676091362294047990150984901378328309018732439132993105298503456118990386874787956531562853761092966360601608686344474153776473423618064247956653040617329924720131088951042943607638400768911418687509102971794831183874 9194612224278666470498792962622483705928596543319872615192020843420300331187947912673880897293409813283310871581773637222802970400476183928964002439042196341516364466205059453971945530167981236808980175521815840041423805650851363860216406786100917261202529259091253586782564262988322832447736315244292959054868118953425890848058892976501794047612282584611446257140288808038415509898695808132311175149886550762441040158179558339977768553109267765787564707842) (cond (Nat.ble i 95) 9194612224278666470498792962622483705928596542917235144510089453152719930110975020318887567417590231665901145806505312768088979546772922037805656074512095166865331827511275883594357200307296248612526239743724803828449945510701418956640317100128597021278217127405407579853198093250829648821272858203946075759905250533299389866340781770696496117717797530488430388524725297202606079500926358375267609991226831501194341790850008507160513360881117662993434284034 9194612224278666470498792962622483705928596542917235144510089453152719930110975020318887567417590231665901145806505312768088979546772922037805656074512095166865331827511275883594357200307296248612526239743724803828449945510701421990382812755161501623772873030333438106455335339881147920399315732148967288698303161087532158655137659636542880270949960423702063809380478354224900764959598255491671804872064422983516195076976345020611948139888049371673689853954))) (cond (Nat.ble i 100) (cond (Nat.ble i 98) (cond (Nat.ble i 97) 18830574818820540920682661638771577704153397733778477047558976133329006073165300569390330687047768247989649668048191235839636708672698811009372437315377073724982195114471380020756259313747214680029809102750880526301761093889962050277091125993947088435412554532183980141908699955640837793645394737593698044495506738082489286091675465588337828383068048221663361051744435440340940874574560032869680533777913225583022885468593168957606420123883736986686364758052866 18830574818820540920682661638771577704153397733778477047558976133329011532584987313896651427082690922007720571041735983595183231444503947167171226844481763950999043506991579846958588018210930391549060823288651612929396081881069429652092867247832955756529127681245100997126577078969373055695867438056688360797893859276193331999265205917808116814021378368104529771422877810779357383781834132117543997077155414980532396381295077548418624570024850029172460972150786) (cond (Nat.ble i 99) 18830574818820540920682661638771577704153397733778074410088341097996752451114711876370718350495575005975554867163421712302865397316035857551905210263210147136519237242134566197140033629860275643810894104986546603731429239901731229968988587507793058319316212185432792255556146649851803143710484674179099414780418684474502848607391306026760785281847207497765373471888326395211081909690941335874185218246070543221506783471744094899132950842846317898097901810225154 18830574818820540920682661638771577704153397734603078587515571643495476564364774145897101976222044001645403759838606727037678358299726821681362318871918491009785354311162506321639291194625653697530925659734188183220291763827964611458520014958594351419359478859187744331917155587892430152887390106897800156667964707562097731853466641992848128039672620669541912072833037745953422919063921877571087656900098091275764673380406867954637799516508290065813968936505346)) (cond (Nat.ble i 102) (cond (Nat.ble i 101) 8983499974868217541421534852196545025772522405834327999847177839379566006132704397216016462913663353367426417517856404320916850215425506777727270659874807346238081654262524232072482982319821725427769932862629508285933014444052544910918081957526687878182983429767810778878494552214088279032133695031430528635846167005817350268459079304390644609265910276818044722180468286310662493897441501761499698390082058266972548562112813594111973986707274279623331842 8983499975391126061653057906139834113609082506940519347898148207039887316959276285884470784069961041021348693019374529515963854538441108667138890652639558152003333054390820391750434246250007700097272306215794332604331696937342402815004323432278180514232372893733857103958890351307073200606861843490991446281449472794972745454494146494712229667691637454629783761208592925797745797404045534516185813118561180884456223977910449653332582434283279375228997634) (cond (Nat.ble i 103) 37679529878589664306088779441814652575327242211483979155560770419808857552323131405563144608119745357348916456530774264993448448257936040561201812041881407667396895332870569867147588071414818378242778528213947983709592740145966054151322420266416565081585703028715298082373074404463744327683891956931193001650829406267160632193761369053808399959268392971471254787227227894004704109080773746790727879501913598466698774467135265883005992557481227704556879433699330 37679529878589664828997299673337706518616330048044080261752118470779225212644442232135033276574066513646604110453049766511573643304940363576803701453501400432147701098121969995443747749366082308428753197716321336874417058544648547438146582580303582102576935960537999795242082382374539135676616970911011364542136388643079959222569049666208419570201928150168431298134749991958122342666940947673580642707256637013715256026043128466040812290115885976808728830152706))))) (cond (Nat.ble i 122) (cond (Nat.ble i 113) (cond (Nat.ble i 109) (cond (Nat.ble i 107) (cond (Nat.ble i 106) (cond (Nat.ble i 105) 13475249961779417791626873411679113911107721100926280207222401051903908288311830582195564695721675437627644867562040822556978517999541395693972086827110913147487479817814255863670155398464079493999401234179904719589269845647231554548561770132423904307893971921334597422166970217052243028905853533757150153993203106581182322698377936691332067984221296593228279330359611583520894038418225885975208606624906504985329859319667152494576740308091133146446172162 37679534370339651217289029647153212057896127545858475345027111112313886583637192006074640700639540712663552020400982366606127945334479621860241234550192650525088936239078127066096322422281444907454102278630604699277554593265631485436744077314430383417496675416150077796709375540249523645898776115773822087102406504516849870441816695527901111319797153657758761935714453944223306257717016855752402192680715797963048513594039621086818185142596607554057499979026434) 56510086730411326929894562274780286260467122199745014805795532672190178692097348308181544562092029407805653344740023643443705199038976134630768703917369992145033728994497501282665550235362612148088441826840784675721487517013589558452559522205065352945922087787902553064743996049254739206815166455730405146080362674662327324742314626651625548598265169262157707233781150444503278950325174293145723382068854767103277838502410143446635156108242754700355983766460419) (cond (Nat.ble i 108) 56510086730411326929894562274780286260467122199745014805795532672190178692097348308181544562092029407805653344740023882514729424194791885863843674287450681218511422307579921290085084618345143034139387784984854217189265354797787644381731910430418623832121581089621105058867035396420853258896808014652179584210871013869196371531415840222775336727814286670579111136392492015445224381725889023836946547440419513530925128098968261727242031334835959234779895358820354 37688715507315037452265859376632037006460354630679414553059901367584950877641027048755165295902965020225583022694770603375233290937480158447272331578197411476826178357085241035223056415381018480980490678981232009600558231163615209973453120078355590827356017509025366754261075868518697400665408892384110242916868616803687768588784543743154583574821490518401245395427251352751641965449824438772890214104286492054284181146617671909480980346249303514837994407200769)) (cond (Nat.ble i 111) (cond (Nat.ble i 110) 37688715507315037452265859376632037006460354630679414553059901367584950877641027048755165295902965020225583023696528638398096900597893020385454308877163985479502968212654156007884499508696702189301244271972888801823360345920582468359909971922593432488704024193579051429186036815200825879517264390016925804150273939815580981327104731204808140258488155654115929992853482730413399980796693324010276622482296058252991888516644651366013120999497122161017455260991488 37679525384648580883563842733065600611362291521398448447282563964482271792628309371746667830546989118739075960745805506387947992725489586677981719075560187859430983329364103709149948794933222879548381491602948708199531398738943479925652880801307189826996842638482834462592606362592894360681117332728668558382966789796648087129739473082277151223259546843089654299922236087683246873272700335387061568121932807671192306252607284515331432240939242129616593945104386) (cond (Nat.ble i 112) 37679525384648580883563842733065600611362291521398448447282563964482271792628309371746667830546989118739075960745805745458972217881305337911056689445640876932908676642446523716569483177915753765599327449747018249667309236523141565854825269026660460713196335940201386456715645709759008412762758895337753621644019635488906892473879789846748842809009442072446238055271687033081876479040901743046379139002741809592486423356633331267586126358054746055684368757690370 37679520897282926213769730466758115456053807204063883480115409890894266752523249772925373796471254474288793124129241258866319343889722192958219159855887006046421409780330255497996753819659411881689866263491110360756171671768646151323853000968455684720634930154757293286397394959478078660594489701039081347228736908869347964166778546902526740321143181016413683905311737335154944162843240949332450539465292048068673395606469117418976851699071647607669914750418944))) (cond (Nat.ble i 118) (cond (Nat.ble i 116) (cond (Nat.ble i 115) (cond (Nat.ble i 114) 37679520897282926213769730466758115456053807204063883480115409890894266752523249772925373796471254474288793125130999293889182953550135054896401137154853580049098199635899170470658196912975095590010619856482767152978973786525613409710309852812693526381982936839310977961322355906160207139446345202359207533592686738366630935460137837557502200461010623973063548355476078087273386352557596511537931353352545869761027930483964025347156811242841765645493238824435712 37688724493006107262827324182629867582986645027093992295212896287215079511700810152509437047427965872191576533207244480256419414127046354135123509609972386012394459302043097298667823359822059263223451341973610662675664458349284172917277121716592503922846798911928765234888698549023719732487254372967298748878484043553111074502527074646318130786067385054503906356033566732188104577661306392593346088406829053040064981760069291747755401701863288671408031713460224) 37688724493006107262827324182629867582986645027093992295212896287215079511700810152509437047427965872191576534209002515279283023787459216073305486908938960015071249157612012271329266453137742971544204934965267454898466573106251431303733973560830345584194805606285002931689837038106076516298834395970846071016422678862343742052392115354995545639357127352889462838886531081321169534811644375130765222852698153955719286528941386684890045085719997762735919574548480) (cond (Nat.ble i 117) 37679529882973996024331195272755946032580097600478461222268404810524395386583032876679645547996255326254786634641715135747505467079288388646070337887661980581989690725288111761441520764100452663932826926483489013831277898954315114267677002606692770264462222797094640274996112588943511213790827498425835918124165485806760226255169542398792978482432091525166184414487184510105142878169570743075825855833058181678235338290107522165327141858392212015107828158038016 37679529882973996024331195272755946032580097600478461222268404810524395386583032876679645547996255326254786635643473170770369076739701250584252315186628554584666480580857026734102963857416136372253580519475145806054080013711282372657167597669886220004513815666084865733638448979318528725480670821093382471972106641294468488639506883946120830892188055312546687558657640796910809778743425354742846413223378364723560566815715202281404170327162327873350403541172224)) (cond (Nat.ble i 120) (cond (Nat.ble i 119) 37688719996870718239898696509603391172859319576294780738575132641122962483413668989429655170903081973589341179810698097033447832973251187509719759465537957489825333469174789696613088611943431512255346014939363465474321184038717435586568412155019541741199310605597707474800778484873482442480228929899416210068661349469810497954992497369489749918295362113447227153435767600127957299156257250740228643234178180469474397421514785115886608886308312307551692132450304 37688719996870718239898696509603391172859319576294780738575132641122967942833355733935975910938004647607412083806000879811857965405469185605700526293609221718518971717263904495476860409722830932095351328468791344324758286786792073348027005976443825897764981967746125758134389861330404897948966910156008059006051228240668573478130782368422044374851423884375685383863810504315018414251927289757996259728859715320826815006538247486262390366440534276571683474112512) (cond (Nat.ble i 121) 37679525386838607001402567599729469622452772150504253843057918605989016429896442262998989953975523000889922783763117547069893859203787797892729604945100073448075164977318539216501638578745808323774788203359984356807480383198858346449757611390292035396551772861717389710353907540389021379234374424702751581502162603916563613651639908267927299767110256467631201787492839965532537708210735112376261749292760424511679297137505056702315056374779525642221789279944704 18830574818820541966499702284441391146189242129400005385091442888590086247595305118920521887042994336315079581501877529313287505770929175413630073195978386358669912258295612445507589619343418947344003028350201012626965004694222134088172514741633177212603425633899393508571618669667032984340165689199699740065642569512659734973206410142222120896780526968403329228028284491039226593645323790784855001110581113857401621051303922771317178215796373597461158555549696)))) (cond (Nat.ble i 131) (cond (Nat.ble i 127) (cond (Nat.ble i 125) (cond (Nat.ble i 124) (cond (Nat.ble i 123) 18830574818820542489408222515964445089478329965960106491282790939560453907916615945492410555497315492612767235424153269902436925973749249662306932977679068196898411336629432581223283680277213763580923655996643907259567160877102713307202807776528498024396646513541022221931756403675204843973138605010408609158665988888095387794931166956247548689850769291324515855702034246192698102670869082612628665985690368019306727433832031172591549043741315988244600027348992 17964807782831369232948065264979653296786252536756001363487495659452869625334504185128376062674842203867451884704766403249509964114838623162945349279410347618875199072207293997364916306508049907718679444453416433163616547408685179087794549908933572137265764860558499492350657031100525670476968462500402044277328250517466917373156824197883484179288527288296738361857002643288107697920415738905252519866130993797830815394694689974522292389646757313055293440) 18839773920602640639104601752866605686475519669297122058524625236264024342268278519575614038181105927605732286963831301924142286643124828290351849255000354998976919153569041377573082383195185216445055277900241853061821423540546392833665561932748408386766669465676478147976164637319488876534975200056530389206421292235549711483133448583112742675896345302470626525854120270801892517033531965390976660556456465272763293578610681677882692437290498928494708990672896) (cond (Nat.ble i 126) 56510086732603493312052016061586193014378830847370391651665639401169965659737130484034280308060334630556943724787893726287397927833365027738280726606926239608158207575305374055826183147863432002156456594032736756475264103235662098917865385264852990096639611010394970839872886031071907436799909430051961960292543597366907305671670279886690197377204873840093852226927145963566804511134805181094786578062643879079850368647774635550346242765113580414185152140283906 56519281342634534156806857213102824912473694432005554835658090566060693967011800402057222178727761870018258519675151373806025790679501468451417317445908046671736067951894351701930661135807312367680888094796110381746996503539029092084066298088751295860572409818837055635486554127495227035825097676098716497437288315678603886076943017450262763662724801081767453110789174364072648947590791552780680680521083210746947663351994292396856789288235127279943590837487617)) (cond (Nat.ble i 129) (cond (Nat.ble i 128) 37688719996870717716734849912971430822214480546514801816321052063642688572079269940922145554489674087837310295277040441309322148480829520221625932446591514110134589128297918264438364334445888360334222373606709150117933609506990504668680018260778372114485947323634709169744319374262266810228784770426501537713059297956387013048365300966341143326516561893612141307048307550497463096249905158018483637116206846512266904638231553865680786980975948062803428175249408 37688719996871788110476137671328720474526164389320173882700322920941363043752752823128394056942146486173468914755104617520256399649282654338174323759154097057724559736931920075483841365689125579123253017419657957470263166536038641932440615549472160825231161158973810105471050782544286005418973379633404741680871882346370181325103985942056961137314881283060869167389109081346869918524023326214239815802039958015422936653375353086956007417587312624316901090136066) (cond (Nat.ble i 130) 37679525386840747265721296519871507365274000169023825293152670693462058760268091547599403576515294341490366340793675589231640721519878479785493741765116435322555461910171976482310581707434042733616396258794900788953307984961016020390958743861094826977714365860975252237721496344410062590665860310737535997725692218986617826614134229510663703458400029241960979145806340981203456608449817900304219169624966175141411663905439705090690337788332367235089625539153922 56510086732602422918310728303228903362067147005390023762713599089370009841894023126227430679296051324081468621109622029297111843631743502962364145723597641241331299375139366164704358540085705768390263679305988732902609944144060033434466178978851389753851322464568982167622873218454608295754178484753687601749156607744264081654937020609634920409046491579779891620673660346475951144984208063340241005882088766761336877811845737906352660641057471372775511180705792))) (cond (Nat.ble i 135) (cond (Nat.ble i 133) (cond (Nat.ble i 132) 56528484938358785599860815831947331108794268743924574626484643301513386603142951257022824457020630757597877751190183733043360946015967416248525305965986422134967029413719649006642733617292512828804973628513040035391607637285572869125519075719311624040329241946921177293914899817418312368979919656981172687011724687815079701022227580751225854465875783103225758820597090822068701890616088800177369025882542859082688739051095833430661513506307874065796357045616640 37697923592594969159788808531815937018535054858433821607147604799095381208210420795887747832782542975416929526792072800546657303817295468018733920966669889573365550590123215569150436815931088821458307907323638803762544743253534281710132795891338700294242779461521383850048842606585580448343331276679689488192028982390202282805194717514328092299290621077741318902282956979964822981078671502715204708545526029564954577736178210380088013929657585293804621390675968) (cond (Nat.ble i 134) 56519290328326674361364686922073409558387721317309043553540151824822702478025173981193032957588920211661087852624654388534446998968209450759472134243676016704562260836964663469416431021570906229514349213022918386547221077890603810475918956609411890381944665832087052334022313857338103850283492782439709856257406130068728852774870048503700702162240489573888036879050708599985740191124353150659848793308771987720859095581134063848233253662836797409496153490194432 75349847177955102300906058782494264172122547886603745308502074807194488602565664435248188378504916096392381220889149963154236312355371605819129715400621582087073915489053211737126303170089631114811801374904237507295853482962771416027703069197558525437226706934532577634418322244033392753488147121565017157827890812304719634116935161904486633398445201331729068237762943998613942468510052906048975256516603086593830540871568323194453319169670944251236888533270528)) (cond (Nat.ble i 137) (cond (Nat.ble i 136) 56519285832191285860834051482362870081863334001112992289165036304776488667052820718619432494301750988229503899484583778413079192928504793747137119930409739751489285057976978125836335073191922818984387374252607362294425576921840207987318531346772044186357909116924964777084737920575226504508716698516578485807646350341467623873175542957843750835126358778787530067023888711564059716917967665067159421228398691011794492372802067577120957689296168356937256358903808 75340652567922991062409929872620342621716000459988214235557630226561818435798375439291139535850888128023113931164626363433005767941804390134500474972508780169380840072600106159854152478810946164290458415585560026917348043439711687014903988414491309157086804303810010365494708108379917487647121903856050254738843286086723836951958692167374834463831950889649214760125704479527537262303154286218201770725718437127934644006574267945813340950489076491657023426920448) (cond (Nat.ble i 138) 18830574821013779265306839450925491845464021794890844080311861203248630812743058708903621794841664030150618089197426091647002918853820792029379190475735516172067823004496954801701874441231640722756854299968535790734868107888622820602387974092538001553516026927738838005298823375701758912803068250196601431742227724531220096928042089570660072046587013191759443173286826276757420172079334302617264350277275994976449764725003492029046093171122024078702526439882752 9212577032060452022691034483524844891152835479622934578085978663140641180729373444386848147263357063157295186586793870609145675255582991450972807524078194163821682908958028365382167108347198783641079420163046876467129987288223451018514024290017196407806279679786203739153107983922636190354753659609130201838522023386386655138368967101670504885170459418689391255372933109408273358569973989712806601988277883442224973948550299664882396043547052510289831395328)))))))

noncomputable def boundB_140 : Nat := Nat.pow 2048 140

noncomputable def buildRM (u k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    let prev := buildRM u k m
    cond (Nat.beq (projR u (valid8Pat m)) k) (Nat.add prev (Nat.pow 2048 m)) prev

theorem digitB_buildRM (u k m : Nat) :
    ∀ j, digitB (buildRM u k m) j = if j < m ∧ projR u (valid8Pat j) = k then 1 else 0 := by
  induction m with
  | zero =>
    intro j; simp only [buildRM, digitB_zero, Nat.not_lt_zero, false_and, ↓reduceIte]
  | succ m ih =>
    intro j
    simp only [buildRM]
    cases hc : Nat.beq (projR u (valid8Pat m)) k
    · simp only [cond_false]
      rw [ih j]
      have hne := (nat_beq_false_iff _ _).mp hc
      by_cases hjm : j = m
      · subst hjm; simp only [hne, and_false, ↓reduceIte]
      · have hlt : (j < m) ↔ (j < m + 1) := by omega
        simp only [hlt]
    · simp only [cond_true]
      have heq := (nat_beq_iff _ _).mp hc
      rw [digitB_add (buildRM u k m) (Nat.pow 2048 m), ih j, digitB_pow]
      · by_cases hjm : j = m
        · subst hjm
          simp only [Nat.lt_irrefl, false_and, ↓reduceIte, Nat.zero_add, Nat.lt_succ_self, heq, and_self]
        · have hne' : m ≠ j := fun h => hjm h.symm
          have hlt : (j < m) ↔ (j < m + 1) := by omega
          simp only [hne', ↓reduceIte, Nat.add_zero, hlt]
      · intro r
        rw [ih r, digitB_pow]
        by_cases hrm : r = m
        · subst hrm; simp only [Nat.lt_irrefl, false_and, ↓reduceIte]; omega
        · have hne' : m ≠ r := fun h => hrm h.symm
          simp only [hne', ↓reduceIte]
          split <;> omega

noncomputable def rmSize : Nat → Nat
  | 0 => 4 | 1 => 16 | 2 => 4 | 3 => 16
  | 4 => 16 | 5 => 4 | 6 => 16 | _ => 4

theorem projL_lt_rmSize (u : Fin 8) (p : Nat) : projL u.val p < rmSize u.val := by
  have hbn : ∀ d, bitN p d < 2 := fun d => Nat.mod_lt _ (by decide)
  revert u
  apply fin8_ind <;>
    (simp only [projL, rmSize, nat_add_eq, nat_mul_eq];
     have := hbn 1; have := hbn 2; have := hbn 4; have := hbn 8;
     have := hbn 16; have := hbn 32; have := hbn 64; have := hbn 128;
     omega)

noncomputable def checkRMAll : Bool :=
  rangeAll 4 0 8 fun u =>
    rangeAll 5 0 (rmSize u) fun k =>
      Nat.beq (rmTable u k) (buildRM u k 140)

theorem checkRMAll_ok : checkRMAll = true := by decide +kernel

theorem rmTable_digit (u : Nat) (hu : u < 8) (k : Nat) (hk : k < rmSize u) (j : Nat) :
    digitB (rmTable u k) j = if j < 140 ∧ projR u (valid8Pat j) = k then 1 else 0 := by
  have h1 := rangeAll_spec (fun u => rangeAll 5 0 (rmSize u) fun k => Nat.beq (rmTable u k) (buildRM u k 140))
    4 0 8 checkRMAll_ok u (Nat.zero_le _) (by omega)
  have hkm := rangeAll_spec (fun k => Nat.beq (rmTable u k) (buildRM u k 140))
    5 0 (rmSize u) h1 k (Nat.zero_le _) (by omega)
  rw [(nat_beq_iff _ _).mp hkm]
  exact digitB_buildRM u k 140 j

noncomputable def adjBSpec (i : Nat) : Nat :=
  let p := valid8Pat i
  Nat.add (rmTable 0 (projL 0 p)) <|
  Nat.add (rmTable 1 (projL 1 p)) <|
  Nat.add (rmTable 2 (projL 2 p)) <|
  Nat.add (rmTable 3 (projL 3 p)) <|
  Nat.add (rmTable 4 (projL 4 p)) <|
  Nat.add (rmTable 5 (projL 5 p)) <|
  Nat.add (rmTable 6 (projL 6 p)) <|
          (rmTable 7 (projL 7 p))

noncomputable def checkValid8Prop (n : Nat) : Bool :=
  let p := valid8Pat n
  Bool.and (Nat.ble (Nat.succ p) 256) <|
  Bool.and (Bool.not (Nat.beq p 0)) <|
  Bool.and (Nat.beq (adjB n) (adjBSpec n)) <|
  Bool.and (Nat.beq (digitB (adjB n) n) 0) <|
           (cond (Nat.ble (Nat.add n 2) 140) (Nat.ble (Nat.succ p) (valid8Pat (Nat.add n 1))) true)

theorem checkValid8Props_ok : rangeAll 8 0 140 checkValid8Prop = true := by decide +kernel

theorem valid8Props_of_lt (i : Nat) (hi : i < 140) :
    valid8Pat i < 256 ∧ valid8Pat i ≠ 0 ∧ adjB i = adjBSpec i ∧ digitB (adjB i) i = 0 ∧
    (i + 1 < 140 → valid8Pat i < valid8Pat (i + 1)) := by
  have h := rangeAll_spec checkValid8Prop 8 0 140 checkValid8Props_ok i (Nat.zero_le i) hi
  simp only [checkValid8Prop, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true',
    nat_beq_false_iff, nat_beq_iff] at h
  rcases h with ⟨hlt, hnz, hadj, hirr, hstep⟩
  refine ⟨by omega, hnz, hadj, hirr, ?_⟩
  intro hi1
  have hble : Nat.ble (Nat.add i 2) 140 = true := by rw [Nat.ble_eq]; change i + 2 ≤ 140; omega
  rw [hble, cond_true, Nat.ble_eq] at hstep
  change Nat.succ (valid8Pat i) ≤ valid8Pat (i + 1) at hstep
  omega

theorem valid8Pat_lt (i : Nat) (hi : i < 140) : valid8Pat i < 256 := (valid8Props_of_lt i hi).1
theorem valid8Pat_ne_zero (i : Nat) (hi : i < 140) : valid8Pat i ≠ 0 := (valid8Props_of_lt i hi).2.1
theorem adjB_eq_spec (i : Nat) (hi : i < 140) : adjB i = adjBSpec i := (valid8Props_of_lt i hi).2.2.1
theorem adjB_irrefl (i : Nat) (hi : i < 140) : digitB (adjB i) i = 0 := (valid8Props_of_lt i hi).2.2.2.1
theorem valid8Pat_step_lt (i : Nat) (hi : i + 1 < 140) : valid8Pat i < valid8Pat (i + 1) :=
  (valid8Props_of_lt i (by omega)).2.2.2.2 hi

theorem valid8Pat_strictMono (i j : Nat) (hij : i < j) (hj : j < 140) :
    valid8Pat i < valid8Pat j := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k
    · subst h; exact valid8Pat_step_lt i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (valid8Pat_step_lt k hj)

theorem valid8Pat_inj (i j : Nat) (hi : i < 140) (hj : j < 140)
    (heq : valid8Pat i = valid8Pat j) : i = j := by
  by_cases hlt : i < j
  · exact False.elim (Nat.ne_of_lt (valid8Pat_strictMono i j hlt hj) heq)
  · by_cases hgt : j < i
    · exact False.elim (Nat.ne_of_gt (valid8Pat_strictMono j i hgt hi) heq)
    · omega

theorem adjB_digit_formula (i : Nat) (hi : i < 140) (k : Nat) :
    let p := valid8Pat i
    let d (u : Nat) := digitB (rmTable u (projL u p)) k
    digitB (adjB i) k =
      d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 := by
  have hle : ∀ (u : Nat) (hu : u < 8) (j : Nat), digitB (rmTable u (projL u (valid8Pat i))) j ≤ 1 := by
    intro u hu j
    rw [rmTable_digit u hu (projL u (valid8Pat i)) (projL_lt_rmSize ⟨u, hu⟩ (valid8Pat i)) j]
    split <;> omega
  have h67 : ∀ j, digitB (Nat.add (rmTable 6 (projL 6 (valid8Pat i))) (rmTable 7 (projL 7 (valid8Pat i)))) j =
      digitB (rmTable 6 (projL 6 (valid8Pat i))) j + digitB (rmTable 7 (projL 7 (valid8Pat i))) j :=
    digitB_add _ _ (fun j => by have := hle 6 (by decide) j; have := hle 7 (by decide) j; omega)
  have h57 : ∀ j, digitB (Nat.add (rmTable 5 (projL 5 (valid8Pat i))) (Nat.add (rmTable 6 (projL 6 (valid8Pat i))) (rmTable 7 (projL 7 (valid8Pat i))))) j =
      digitB (rmTable 5 (projL 5 (valid8Pat i))) j + digitB (rmTable 6 (projL 6 (valid8Pat i))) j + digitB (rmTable 7 (projL 7 (valid8Pat i))) j := fun j => by
    rw [digitB_add _ _ (fun r => by rw [h67 r]; have := hle 5 (by decide) r; have := hle 6 (by decide) r; have := hle 7 (by decide) r; omega), h67 j]; omega
  have h47 : ∀ j, digitB (Nat.add (rmTable 4 (projL 4 (valid8Pat i))) (Nat.add (rmTable 5 (projL 5 (valid8Pat i))) (Nat.add (rmTable 6 (projL 6 (valid8Pat i))) (rmTable 7 (projL 7 (valid8Pat i)))))) j =
      digitB (rmTable 4 (projL 4 (valid8Pat i))) j + digitB (rmTable 5 (projL 5 (valid8Pat i))) j + digitB (rmTable 6 (projL 6 (valid8Pat i))) j + digitB (rmTable 7 (projL 7 (valid8Pat i))) j := fun j => by
    rw [digitB_add _ _ (fun r => by rw [h57 r]; have := hle 4 (by decide) r; have := hle 5 (by decide) r; have := hle 6 (by decide) r; have := hle 7 (by decide) r; omega), h57 j]; omega
  have h37 : ∀ j, digitB (Nat.add (rmTable 3 (projL 3 (valid8Pat i))) (Nat.add (rmTable 4 (projL 4 (valid8Pat i))) (Nat.add (rmTable 5 (projL 5 (valid8Pat i))) (Nat.add (rmTable 6 (projL 6 (valid8Pat i))) (rmTable 7 (projL 7 (valid8Pat i))))))) j =
      digitB (rmTable 3 (projL 3 (valid8Pat i))) j + digitB (rmTable 4 (projL 4 (valid8Pat i))) j + digitB (rmTable 5 (projL 5 (valid8Pat i))) j + digitB (rmTable 6 (projL 6 (valid8Pat i))) j + digitB (rmTable 7 (projL 7 (valid8Pat i))) j := fun j => by
    rw [digitB_add _ _ (fun r => by rw [h47 r]; have := hle 3 (by decide) r; have := hle 4 (by decide) r; have := hle 5 (by decide) r; have := hle 6 (by decide) r; have := hle 7 (by decide) r; omega), h47 j]; omega
  have h27 : ∀ j, digitB (Nat.add (rmTable 2 (projL 2 (valid8Pat i))) (Nat.add (rmTable 3 (projL 3 (valid8Pat i))) (Nat.add (rmTable 4 (projL 4 (valid8Pat i))) (Nat.add (rmTable 5 (projL 5 (valid8Pat i))) (Nat.add (rmTable 6 (projL 6 (valid8Pat i))) (rmTable 7 (projL 7 (valid8Pat i)))))))) j =
      digitB (rmTable 2 (projL 2 (valid8Pat i))) j + digitB (rmTable 3 (projL 3 (valid8Pat i))) j + digitB (rmTable 4 (projL 4 (valid8Pat i))) j + digitB (rmTable 5 (projL 5 (valid8Pat i))) j + digitB (rmTable 6 (projL 6 (valid8Pat i))) j + digitB (rmTable 7 (projL 7 (valid8Pat i))) j := fun j => by
    rw [digitB_add _ _ (fun r => by rw [h37 r]; have := hle 2 (by decide) r; have := hle 3 (by decide) r; have := hle 4 (by decide) r; have := hle 5 (by decide) r; have := hle 6 (by decide) r; have := hle 7 (by decide) r; omega), h37 j]; omega
  have h17 : ∀ j, digitB (Nat.add (rmTable 1 (projL 1 (valid8Pat i))) (Nat.add (rmTable 2 (projL 2 (valid8Pat i))) (Nat.add (rmTable 3 (projL 3 (valid8Pat i))) (Nat.add (rmTable 4 (projL 4 (valid8Pat i))) (Nat.add (rmTable 5 (projL 5 (valid8Pat i))) (Nat.add (rmTable 6 (projL 6 (valid8Pat i))) (rmTable 7 (projL 7 (valid8Pat i))))))))) j =
      digitB (rmTable 1 (projL 1 (valid8Pat i))) j + digitB (rmTable 2 (projL 2 (valid8Pat i))) j + digitB (rmTable 3 (projL 3 (valid8Pat i))) j + digitB (rmTable 4 (projL 4 (valid8Pat i))) j + digitB (rmTable 5 (projL 5 (valid8Pat i))) j + digitB (rmTable 6 (projL 6 (valid8Pat i))) j + digitB (rmTable 7 (projL 7 (valid8Pat i))) j := fun j => by
    rw [digitB_add _ _ (fun r => by rw [h27 r]; have := hle 1 (by decide) r; have := hle 2 (by decide) r; have := hle 3 (by decide) r; have := hle 4 (by decide) r; have := hle 5 (by decide) r; have := hle 6 (by decide) r; have := hle 7 (by decide) r; omega), h27 j]; omega
  rw [adjB_eq_spec i hi, adjBSpec]
  rw [digitB_add _ _ (fun r => by rw [h17 r]; have := hle 0 (by decide) r; have := hle 1 (by decide) r; have := hle 2 (by decide) r; have := hle 3 (by decide) r; have := hle 4 (by decide) r; have := hle 5 (by decide) r; have := hle 6 (by decide) r; have := hle 7 (by decide) r; omega), h17 k]
  dsimp only
  omega

theorem adjB_digit_le_eight (i : Nat) (hi : i < 140) (k : Nat) :
    digitB (adjB i) k ≤ 8 := by
  have hf := adjB_digit_formula i hi k
  have hle : ∀ (u : Nat) (hu : u < 8), digitB (rmTable u (projL u (valid8Pat i))) k ≤ 1 := fun u hu => by
    rw [rmTable_digit u hu (projL u (valid8Pat i)) (projL_lt_rmSize ⟨u, hu⟩ (valid8Pat i)) k]
    split <;> omega
  have := hle 0 (by decide); have := hle 1 (by decide); have := hle 2 (by decide); have := hle 3 (by decide)
  have := hle 4 (by decide); have := hle 5 (by decide); have := hle 6 (by decide); have := hle 7 (by decide)
  dsimp only at hf
  omega

def Compat8 (i j : Nat) : Prop :=
  ∀ u : Fin 8, Blocks (255, valid8Pat i) (255, valid8Pat j) u 255

theorem adjB_zero_imp_compat (i j : Nat) (hi : i < 140) (hj : j < 140)
    (hz : digitB (adjB i) j = 0) : Compat8 i j ∧ Compat8 j i := by
  have hf := adjB_digit_formula i hi j
  dsimp only at hf
  rw [hz] at hf
  have hterm : ∀ u : Fin 8, digitB (rmTable u.val (projL u.val (valid8Pat i))) j = 0 := by
    apply fin8_ind <;> (dsimp only; omega)
  have hne : ∀ u : Fin 8, projL u.val (valid8Pat i) ≠ projR u.val (valid8Pat j) := by
    intro u heq
    have h0 := hterm u
    rw [rmTable_digit u.val u.isLt (projL u.val (valid8Pat i)) (projL_lt_rmSize u (valid8Pat i)) j] at h0
    rw [if_pos ⟨hj, heq.symm⟩] at h0
    omega
  refine ⟨fun u => proj_ne_imp_blocks (valid8Pat i) (valid8Pat j) u (hne u), ?_⟩
  intro u
  apply proj_ne_imp_blocks (valid8Pat j) (valid8Pat i) u
  intro heq
  have hneg := hne (negDir u)
  rw [projL_negDir, projR_negDir] at hneg
  exact hneg heq.symm

/-! ## 5. Packed Dynamic-Twin Independent Set Trees (`ISTree`) -/

noncomputable def unpackList : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n =>
    match Nat.beq n 0 with
    | true => []
    | false => Nat.sub (Nat.mod n 256) 1 :: unpackList fuel (Nat.div n 256)

noncomputable def packedLen : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    match Nat.beq n 0 with
    | true => 0
    | false => Nat.add 1 (packedLen fuel (Nat.div n 256))

theorem packedLen_eq (fuel n : Nat) : packedLen fuel n = (unpackList fuel n).length := by
  induction fuel generalizing n with
  | zero => rfl
  | succ f ih =>
    simp only [packedLen, unpackList]
    cases Nat.beq n 0
    · simp only [List.length_cons, nat_add_eq, ih]; omega
    · rfl

inductive ISTree where
  | L (vs : Nat)
  | I (vs : Nat) (sub : ISTree)
  | B (cls : Nat) (ex inc : ISTree)

noncomputable def ISTree.count : ISTree → Nat
  | .L vs => Nat.pow 2 (packedLen 20 vs)
  | .I vs sub => Nat.mul (Nat.pow 2 (packedLen 20 vs)) sub.count
  | .B cls ex inc => Nat.add ex.count (Nat.mul (Nat.sub (Nat.pow 2 (packedLen 20 cls)) 1) inc.count)

noncomputable def sublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let r := sublists xs
    r ++ r.map (x :: ·)

noncomputable def nonemptySublists (xs : List Nat) : List (List Nat) :=
  (sublists xs).tail

noncomputable def ISTree.toList : ISTree → List (List Nat)
  | .L vs => sublists (unpackList 20 vs)
  | .I vs sub => (sublists (unpackList 20 vs)).flatMap (fun a => sub.toList.map (a ++ ·))
  | .B cls ex inc =>
    ex.toList ++ (nonemptySublists (unpackList 20 cls)).flatMap (fun a => inc.toList.map (a ++ ·))

theorem sublists_length (xs : List Nat) : (sublists xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sublists, List.length_append, List.length_map, List.length_cons, Nat.pow_succ, ih]
    omega

theorem sublists_head_nil (xs : List Nat) : ∃ tl, sublists xs = [] :: tl := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    rcases ih with ⟨tl, htl⟩
    refine ⟨tl ++ (sublists xs).map (x :: ·), ?_⟩
    simp only [sublists, htl, List.cons_append]

theorem nonemptySublists_length (xs : List Nat) :
    (nonemptySublists xs).length = 2 ^ xs.length - 1 := by
  rcases sublists_head_nil xs with ⟨tl, htl⟩
  have hlen := sublists_length xs
  rw [htl, List.length_cons] at hlen
  simp only [nonemptySublists, htl, List.tail_cons]
  omega

theorem mem_sublists_subset {xs a : List Nat} (ha : a ∈ sublists xs) :
    ∀ v ∈ a, v ∈ xs := by
  induction xs generalizing a with
  | nil =>
    simp only [sublists, List.mem_singleton] at ha
    subst ha
    intro v hv; cases hv
  | cons x xs ih =>
    simp only [sublists, List.mem_append, List.mem_map] at ha
    rcases ha with h1 | ⟨b, hb, rfl⟩
    · intro v hv; exact List.mem_cons_of_mem x (ih h1 v hv)
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hb v hv)

theorem mem_nonemptySublists_ne_nil {xs a : List Nat} (ha : a ∈ nonemptySublists xs) :
    a ≠ [] := by
  induction xs generalizing a with
  | nil => simp only [nonemptySublists, sublists, List.tail_cons, List.not_mem_nil] at ha
  | cons x xs ih =>
    rcases sublists_head_nil xs with ⟨tl, htl⟩
    simp only [nonemptySublists, sublists, htl, List.cons_append, List.tail_cons,
      List.mem_append, List.mem_map] at ha
    rcases ha with h1 | ⟨b, _, rfl⟩
    · exact ih (by simpa only [nonemptySublists, htl, List.tail_cons] using h1)
    · exact List.cons_ne_nil x b

theorem mem_nonemptySublists_nonempty {xs a : List Nat} (ha : a ∈ nonemptySublists xs) :
    (∃ v ∈ a, v ∈ xs) ∧ ∀ v ∈ a, v ∈ xs := by
  have hsub : ∀ v ∈ a, v ∈ xs := by
    rcases sublists_head_nil xs with ⟨tl, htl⟩
    have hmem : a ∈ sublists xs := by
      rw [htl]; exact List.mem_cons_of_mem [] (by simpa only [nonemptySublists, htl, List.tail_cons] using ha)
    exact mem_sublists_subset hmem
  refine ⟨?_, hsub⟩
  have hne := mem_nonemptySublists_ne_nil ha
  cases a with
  | nil => exact False.elim (hne rfl)
  | cons v vs => exact ⟨v, List.mem_cons_self, hsub v List.mem_cons_self⟩

def DiffSet (a b : List Nat) : Prop := ∃ v, (v ∈ a) ≠ (v ∈ b)

theorem sublists_pairwise_diff {xs : List Nat} (hnd : xs.Pairwise (· ≠ ·)) :
    (sublists xs).Pairwise DiffSet := by
  induction xs with
  | nil => simp only [sublists, List.pairwise_singleton]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hnd
    rcases hnd with ⟨hxnot, hxs⟩
    have ihr := ih hxs
    simp only [sublists]
    rw [List.pairwise_append]
    refine ⟨ihr, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ihr
      intro a b ha hb ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have hvx : v ≠ x := by
        intro hEq; subst hEq
        have h1 : v ∉ a := fun h => hxnot v (mem_sublists_subset ha v h) rfl
        have h2 : v ∉ b := fun h => hxnot v (mem_sublists_subset hb v h) rfl
        exact hv (propext ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩)
      simp only [List.mem_cons, hvx, false_or, hv, ne_eq, not_false_eq_true]
    · intro a ha b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨c, _, rfl⟩
      refine ⟨x, ?_⟩
      have hna : x ∉ a := fun h => hxnot x (mem_sublists_subset ha x h) rfl
      intro heq
      exact hna (heq.mpr List.mem_cons_self)

theorem nonemptySublists_pairwise_diff {xs : List Nat} (hnd : xs.Pairwise (· ≠ ·)) :
    (nonemptySublists xs).Pairwise DiffSet := by
  rcases sublists_head_nil xs with ⟨tl, htl⟩
  have hp := sublists_pairwise_diff hnd
  rw [htl, List.pairwise_cons] at hp
  simpa only [nonemptySublists, htl, List.tail_cons] using hp.2

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk x List.mem_cons_self, ih (fun a ha => hk a (List.mem_cons_of_mem x ha))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem ISTree_toList_length (t : ISTree) : t.toList.length = t.count := by
  induction t with
  | L vs =>
    simp only [ISTree.toList, ISTree.count, nat_pow_eq, packedLen_eq]
    exact sublists_length _
  | I vs sub ih =>
    simp only [ISTree.toList, ISTree.count, nat_pow_eq, packedLen_eq]
    rw [length_flatMap_const _ _ sub.count (fun a _ => by rw [List.length_map, ih]),
        sublists_length]
    rfl
  | B cls ex inc ih1 ih2 =>
    simp only [ISTree.toList, ISTree.count, List.length_append, nat_add_eq, nat_sub_eq, nat_pow_eq, packedLen_eq]
    rw [ih1, length_flatMap_const _ _ inc.count (fun a _ => by rw [List.length_map, ih2]),
        nonemptySublists_length]
    rfl

-- Base-2048 single-accumulator checker (direct on packed Nat, zero List allocation!)
noncomputable def checkIndepB : Nat → Nat → Nat → List Nat → Option (Nat × Nat × Nat)
  | budget, fEx, fInc, [] => some (budget, fEx, fInc)
  | 0, _, _, _ :: _ => none
  | budget + 1, fEx, fInc, v :: vs =>
    match Bool.and (Nat.ble (Nat.succ v) 140) (Nat.beq (digitB fInc v) 0) with
    | true =>
      let pB := Nat.pow 2048 v
      checkIndepB budget (Nat.add fEx pB) (Nat.add fInc (Nat.add (adjB v) pB)) vs
    | false => none

noncomputable def checkIndepPacked : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, budget, fEx, fInc, _ => some (budget, fEx, fInc)
  | fuel + 1, budget, fEx, fInc, n =>
    match Nat.beq n 0 with
    | true => some (budget, fEx, fInc)
    | false =>
      match budget with
      | 0 => none
      | budget' + 1 =>
        let v := Nat.sub (Nat.mod n 256) 1
        match Bool.and (Nat.ble (Nat.succ v) 140) (Nat.beq (digitB fInc v) 0) with
        | true =>
          let pB := Nat.pow 2048 v
          checkIndepPacked fuel budget' (Nat.add fEx pB) (Nat.add fInc (Nat.add (adjB v) pB)) (Nat.div n 256)
        | false => none

theorem checkIndepPacked_eq (fuel budget fEx fInc n : Nat) :
    checkIndepPacked fuel budget fEx fInc n = checkIndepB budget fEx fInc (unpackList fuel n) := by
  induction fuel generalizing budget fEx fInc n with
  | zero => cases budget <;> rfl
  | succ f ih =>
    simp only [checkIndepPacked, unpackList]
    cases Nat.beq n 0 <;> dsimp only
    · cases budget with
      | zero => rfl
      | succ b =>
        simp only [checkIndepB]
        cases Bool.and (Nat.ble (Nat.succ (Nat.sub (Nat.mod n 256) 1)) 140)
            (Nat.beq (digitB fInc (Nat.sub (Nat.mod n 256) 1)) 0) with
        | false => rfl
        | true => exact ih b _ _ (Nat.div n 256)
    · cases budget <;> rfl

theorem checkIndepB_spec (budget fEx0 fInc0 budget1 fEx1 fInc1 : Nat) (vs : List Nat)
    (hb_le : budget ≤ 254)
    (hEx_bd : ∀ k, digitB fEx0 k ≤ 2040 - 8 * budget)
    (hInc_bd : ∀ k, digitB fInc0 k ≤ 2040 - 8 * budget)
    (h : checkIndepB budget fEx0 fInc0 vs = some (budget1, fEx1, fInc1)) :
    budget1 ≤ 254 ∧
    (∀ k, digitB fEx1 k ≤ 2040 - 8 * budget1) ∧
    (∀ k, digitB fInc1 k ≤ 2040 - 8 * budget1) ∧
    (∀ k, digitB fEx0 k ≤ digitB fEx1 k) ∧
    (∀ k, digitB fInc0 k ≤ digitB fInc1 k) ∧
    (∀ v ∈ vs, v < 140 ∧ digitB fInc0 v = 0 ∧ 1 ≤ digitB fEx1 v ∧ 1 ≤ digitB fInc1 v) ∧
    vs.Pairwise (· ≠ ·) ∧
    (∀ u ∈ vs, ∀ w ∈ vs, Compat8 u w) ∧
    (∀ u ∈ vs, ∀ k, digitB (adjB u) k ≤ digitB fInc1 k) := by
  induction vs generalizing budget fEx0 fInc0 with
  | nil =>
    simp only [checkIndepB, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨hb_le, hEx_bd, hInc_bd, (fun _ => Nat.le_refl _), (fun _ => Nat.le_refl _),
      (fun _ hv => by cases hv), List.Pairwise.nil, (fun _ hu => by cases hu), (fun _ hu => by cases hu)⟩
  | cons v vs ih =>
    cases budget with
    | zero => simp only [checkIndepB] at h; cases h
    | succ b =>
      simp only [checkIndepB] at h
      cases hcond : Bool.and (Nat.ble (Nat.succ v) 140) (Nat.beq (digitB fInc0 v) 0)
      · rw [hcond] at h; cases h
      · rw [hcond] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, nat_beq_iff] at hcond
        rcases hcond with ⟨hvlt_s, hvzero⟩
        have hvlt : v < 140 := by omega
        have hstep_vec : ∀ k, digitB (Nat.add (adjB v) (Nat.pow 2048 v)) k =
            digitB (adjB v) k + (if v = k then 1 else 0) := by
          intro k
          rw [digitB_add (adjB v) (Nat.pow 2048 v), digitB_pow]
          intro j
          rw [digitB_pow]
          have hle := adjB_digit_le_eight v hvlt j
          split <;> omega
        have hstep_le8 : ∀ k, digitB (Nat.add (adjB v) (Nat.pow 2048 v)) k ≤ 8 := by
          intro k
          rw [hstep_vec k]
          by_cases hvk : v = k
          · subst hvk; rw [if_pos rfl, adjB_irrefl v hvlt]; omega
          · rw [if_neg hvk]; have := adjB_digit_le_eight v hvlt k; omega
        have hfEx_step : ∀ k, digitB (Nat.add fEx0 (Nat.pow 2048 v)) k =
            digitB fEx0 k + (if v = k then 1 else 0) := by
          intro k
          rw [digitB_add fEx0 (Nat.pow 2048 v), digitB_pow]
          intro j
          rw [digitB_pow]
          have := hEx_bd j
          split <;> omega
        have hfInc_step : ∀ k, digitB (Nat.add fInc0 (Nat.add (adjB v) (Nat.pow 2048 v))) k =
            digitB fInc0 k + digitB (Nat.add (adjB v) (Nat.pow 2048 v)) k := by
          intro k
          rw [digitB_add]
          intro j
          have := hInc_bd j
          have := hstep_le8 j
          omega
        have hEx_bd' : ∀ k, digitB (Nat.add fEx0 (Nat.pow 2048 v)) k ≤ 2040 - 8 * b := by
          intro k; rw [hfEx_step k]; have := hEx_bd k; split <;> omega
        have hInc_bd' : ∀ k, digitB (Nat.add fInc0 (Nat.add (adjB v) (Nat.pow 2048 v))) k ≤ 2040 - 8 * b := by
          intro k; rw [hfInc_step k]; have := hInc_bd k; have := hstep_le8 k; omega
        rcases ih b _ _ (by omega) hEx_bd' hInc_bd' h with
          ⟨hb1, hEx1, hInc1, hEx_mono, hInc_mono, hmem, hnd, hind, hadj_le⟩
        have hv_not_mem : v ∉ vs := by
          intro hvin
          have hz := (hmem v hvin).2.1
          rw [hfInc_step v, hstep_vec v, if_pos rfl] at hz
          omega
        have hv_nonadj_vs : ∀ w ∈ vs, digitB (adjB v) w = 0 := by
          intro w hwin
          have hz := (hmem w hwin).2.1
          rw [hfInc_step w, hstep_vec w] at hz
          omega
        refine ⟨hb1, hEx1, hInc1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k; have h1 := hEx_mono k; rw [hfEx_step k] at h1; omega
        · intro k; have h1 := hInc_mono k; rw [hfInc_step k] at h1; omega
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hwin
          · refine ⟨hvlt, hvzero, ?_, ?_⟩
            · have h1 := hEx_mono w; rw [hfEx_step w, if_pos rfl] at h1; omega
            · have h1 := hInc_mono w; rw [hfInc_step w, hstep_vec w, if_pos rfl] at h1; omega
          · rcases hmem w hwin with ⟨h1, h2, h3, h4⟩
            rw [hfInc_step w] at h2
            exact ⟨h1, by omega, h3, h4⟩
        · rw [List.pairwise_cons]
          exact ⟨fun w hw heq => hv_not_mem (heq ▸ hw), hnd⟩
        · intro u hu w hw
          simp only [List.mem_cons] at hu hw
          rcases hu with rfl | hu <;> rcases hw with rfl | hw
          · exact (adjB_zero_imp_compat _ _ hvlt hvlt (adjB_irrefl _ hvlt)).1
          · exact (adjB_zero_imp_compat _ w hvlt (hmem w hw).1 (hv_nonadj_vs w hw)).1
          · exact (adjB_zero_imp_compat _ u hvlt (hmem u hu).1 (hv_nonadj_vs u hu)).2
          · exact hind u hu w hw
        · intro u hu k
          simp only [List.mem_cons] at hu
          rcases hu with rfl | hu
          · have h1 := hInc_mono k
            rw [hfInc_step k, hstep_vec k] at h1
            omega
          · exact hadj_le u hu k

noncomputable def checkTreeB (budget forb : Nat) : ISTree → Bool
  | .L vs => (checkIndepPacked 20 budget forb forb vs).isSome
  | .I vs sub =>
    match checkIndepPacked 20 budget forb forb vs with
    | none => false
    | some (b', _, fInc') => checkTreeB b' fInc' sub
  | .B cls ex inc =>
    match checkIndepPacked 20 budget forb forb cls with
    | none => false
    | some (b', fEx', fInc') =>
      Bool.and (checkTreeB b' fEx' ex) (checkTreeB b' fInc' inc)

def ValidIS (forb : Nat) (S : List Nat) : Prop :=
  (∀ v ∈ S, v < 140 ∧ digitB forb v = 0) ∧
  (∀ u ∈ S, ∀ w ∈ S, Compat8 u w)

theorem checkTreeB_sound (budget forb : Nat) (t : ISTree)
    (hb_le : budget ≤ 254)
    (hforb_bd : ∀ k, digitB forb k ≤ 2040 - 8 * budget)
    (h : checkTreeB budget forb t = true) :
    (∀ S ∈ t.toList, ValidIS forb S) ∧ t.toList.Pairwise DiffSet := by
  induction t generalizing budget forb with
  | L vs =>
    simp only [checkTreeB, checkIndepPacked_eq, Option.isSome_iff_exists] at h
    rcases h with ⟨⟨b', fEx', fInc'⟩, hci⟩
    rcases checkIndepB_spec budget forb forb b' fEx' fInc' (unpackList 20 vs) hb_le hforb_bd hforb_bd hci with
      ⟨_, _, _, _, _, hmem, hnd, hind, _⟩
    refine ⟨?_, sublists_pairwise_diff hnd⟩
    intro S hS
    have hsub := mem_sublists_subset hS
    exact ⟨fun v hv => ⟨(hmem v (hsub v hv)).1, (hmem v (hsub v hv)).2.1⟩,
           fun u hu w hw => hind u (hsub u hu) w (hsub w hw)⟩
  | I vs sub ih =>
    simp only [checkTreeB, checkIndepPacked_eq] at h
    cases hci : checkIndepB budget forb forb (unpackList 20 vs) with
    | none => rw [hci] at h; exact Bool.noConfusion h
    | some p =>
      rcases p with ⟨b', fEx', fInc'⟩
      rw [hci] at h
      rcases checkIndepB_spec budget forb forb b' fEx' fInc' (unpackList 20 vs) hb_le hforb_bd hforb_bd hci with
        ⟨hb', _, hInc_bd', _, hInc_mono, hmem, hnd, hind, hadj_le⟩
      rcases ih b' fInc' hb' hInc_bd' h with ⟨hsubV, hsubP⟩
      have hdisj : ∀ b ∈ sub.toList, ∀ v ∈ unpackList 20 vs, v ∉ b := by
        intro b hb v hvvs hvb
        have h0 := (hsubV b hb).1 v hvb |>.2
        have h1 := (hmem v hvvs).2.2.2
        omega
      have hnonadj : ∀ b ∈ sub.toList, ∀ u ∈ unpackList 20 vs, ∀ w ∈ b, Compat8 u w ∧ Compat8 w u := by
        intro b hb u huvs w hwb
        have h0 := (hsubV b hb).1 w hwb
        have h1 := hadj_le u huvs w
        exact adjB_zero_imp_compat u w (hmem u huvs).1 h0.1 (by omega)
      refine ⟨?_, ?_⟩
      · intro S hS
        simp only [ISTree.toList, List.mem_flatMap, List.mem_map] at hS
        rcases hS with ⟨a, ha, b, hb, rfl⟩
        have hsub_a := mem_sublists_subset ha
        refine ⟨?_, ?_⟩
        · intro v hv
          rw [List.mem_append] at hv
          rcases hv with hva | hvb
          · exact ⟨(hmem v (hsub_a v hva)).1, (hmem v (hsub_a v hva)).2.1⟩
          · rcases (hsubV b hb).1 v hvb with ⟨hlt, h0⟩
            have hmono := hInc_mono v
            exact ⟨hlt, by omega⟩
        · intro u hu w hw
          rw [List.mem_append] at hu hw
          rcases hu with hu | hu <;> rcases hw with hw | hw
          · exact hind u (hsub_a u hu) w (hsub_a w hw)
          · exact (hnonadj b hb u (hsub_a u hu) w hw).1
          · exact (hnonadj b hb w (hsub_a w hw) u hu).2
          · exact (hsubV b hb).2 u hu w hw
      · simp only [ISTree.toList]
        rw [List.pairwise_flatMap]
        refine ⟨?_, ?_⟩
        · intro a ha
          rw [List.pairwise_map]
          refine List.Pairwise.imp_of_mem ?_ hsubP
          intro b1 b2 hb1 hb2 ⟨v, hv⟩
          refine ⟨v, ?_⟩
          have hvna : v ∉ a := by
            intro hva
            have hvvs := mem_sublists_subset ha v hva
            have h1 := hdisj b1 hb1 v hvvs
            have h2 := hdisj b2 hb2 v hvvs
            exact hv (propext ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩)
          simp only [List.mem_append, hvna, false_or, hv, ne_eq, not_false_eq_true]
        · refine List.Pairwise.imp_of_mem ?_ (sublists_pairwise_diff hnd)
          intro a1 a2 ha1 ha2 ⟨v, hv⟩ x hx y hy
          rw [List.mem_map] at hx hy
          rcases hx with ⟨b1, hb1, rfl⟩
          rcases hy with ⟨b2, hb2, rfl⟩
          refine ⟨v, ?_⟩
          have hvs : v ∈ unpackList 20 vs := by
            by_cases h1 : v ∈ a1
            · exact mem_sublists_subset ha1 v h1
            · by_cases h2 : v ∈ a2
              · exact mem_sublists_subset ha2 v h2
              · exact False.elim (hv (propext ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩))
          have hnb1 := hdisj b1 hb1 v hvs
          have hnb2 := hdisj b2 hb2 v hvs
          simp only [List.mem_append, hnb1, hnb2, or_false, hv, ne_eq, not_false_eq_true]
  | B cls ex inc ih1 ih2 =>
    simp only [checkTreeB, checkIndepPacked_eq] at h
    cases hci : checkIndepB budget forb forb (unpackList 20 cls) with
    | none => rw [hci] at h; exact Bool.noConfusion h
    | some p =>
      rcases p with ⟨b', fEx', fInc'⟩
      rw [hci] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨hex, hinc⟩
      rcases checkIndepB_spec budget forb forb b' fEx' fInc' (unpackList 20 cls) hb_le hforb_bd hforb_bd hci with
        ⟨hb', hEx_bd', hInc_bd', hEx_mono, hInc_mono, hmem, hnd, hind, hadj_le⟩
      rcases ih1 b' fEx' hb' hEx_bd' hex with ⟨hexV, hexP⟩
      rcases ih2 b' fInc' hb' hInc_bd' hinc with ⟨hincV, hincP⟩
      have h_not_in_ex : ∀ S ∈ ex.toList, ∀ v ∈ unpackList 20 cls, v ∉ S := by
        intro S hS v hvcls hvS
        have h0 := (hexV S hS).1 v hvS |>.2
        have h1 := (hmem v hvcls).2.2.1
        omega
      have h_not_in_inc : ∀ b ∈ inc.toList, ∀ v ∈ unpackList 20 cls, v ∉ b := by
        intro b hb v hvcls hvb
        have h0 := (hincV b hb).1 v hvb |>.2
        have h1 := (hmem v hvcls).2.2.2
        omega
      have hnonadj : ∀ b ∈ inc.toList, ∀ u ∈ unpackList 20 cls, ∀ w ∈ b, Compat8 u w ∧ Compat8 w u := by
        intro b hb u hucls w hwb
        have h0 := (hincV b hb).1 w hwb
        have h1 := hadj_le u hucls w
        exact adjB_zero_imp_compat u w (hmem u hucls).1 h0.1 (by omega)
      refine ⟨?_, ?_⟩
      · intro S hS
        simp only [ISTree.toList, List.mem_append, List.mem_flatMap, List.mem_map] at hS
        rcases hS with hS1 | ⟨a, ha, b, hb, rfl⟩
        · refine ⟨?_, (hexV S hS1).2⟩
          intro v hv
          rcases (hexV S hS1).1 v hv with ⟨hlt, h0⟩
          have hmono := hEx_mono v
          exact ⟨hlt, by omega⟩
        · have hsub_a := (mem_nonemptySublists_nonempty ha).2
          refine ⟨?_, ?_⟩
          · intro v hv
            rw [List.mem_append] at hv
            rcases hv with hva | hvb
            · exact ⟨(hmem v (hsub_a v hva)).1, (hmem v (hsub_a v hva)).2.1⟩
            · rcases (hincV b hb).1 v hvb with ⟨hlt, h0⟩
              have hmono := hInc_mono v
              exact ⟨hlt, by omega⟩
          · intro u hu w hw
            rw [List.mem_append] at hu hw
            rcases hu with hu | hu <;> rcases hw with hw | hw
            · exact hind u (hsub_a u hu) w (hsub_a w hw)
            · exact (hnonadj b hb u (hsub_a u hu) w hw).1
            · exact (hnonadj b hb w (hsub_a w hw) u hu).2
            · exact (hincV b hb).2 u hu w hw
      · simp only [ISTree.toList]
        rw [List.pairwise_append]
        refine ⟨hexP, ?_, ?_⟩
        · rw [List.pairwise_flatMap]
          refine ⟨?_, ?_⟩
          · intro a ha
            have hsub_a := (mem_nonemptySublists_nonempty ha).2
            rw [List.pairwise_map]
            refine List.Pairwise.imp_of_mem ?_ hincP
            intro b1 b2 hb1 hb2 ⟨v, hv⟩
            refine ⟨v, ?_⟩
            have hvna : v ∉ a := by
              intro hva
              have hvcls := hsub_a v hva
              have h1 := h_not_in_inc b1 hb1 v hvcls
              have h2 := h_not_in_inc b2 hb2 v hvcls
              exact hv (propext ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩)
            simp only [List.mem_append, hvna, false_or, hv, ne_eq, not_false_eq_true]
          · refine List.Pairwise.imp_of_mem ?_ (nonemptySublists_pairwise_diff hnd)
            intro a1 a2 ha1 ha2 ⟨v, hv⟩ x hx y hy
            rw [List.mem_map] at hx hy
            rcases hx with ⟨b1, hb1, rfl⟩
            rcases hy with ⟨b2, hb2, rfl⟩
            refine ⟨v, ?_⟩
            have hvcls : v ∈ unpackList 20 cls := by
              by_cases h1 : v ∈ a1
              · exact (mem_nonemptySublists_nonempty ha1).2 v h1
              · by_cases h2 : v ∈ a2
                · exact (mem_nonemptySublists_nonempty ha2).2 v h2
                · exact False.elim (hv (propext ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩))
            have hnb1 := h_not_in_inc b1 hb1 v hvcls
            have hnb2 := h_not_in_inc b2 hb2 v hvcls
            simp only [List.mem_append, hnb1, hnb2, or_false, hv, ne_eq, not_false_eq_true]
        · intro x hx y hy
          rw [List.mem_flatMap] at hy
          rcases hy with ⟨a, ha, hy'⟩
          rw [List.mem_map] at hy'
          rcases hy' with ⟨b, _, rfl⟩
          rcases (mem_nonemptySublists_nonempty ha).1 with ⟨v, hva, hvcls⟩
          refine ⟨v, ?_⟩
          have hnx := h_not_in_ex x hx v hvcls
          intro heq
          exact hnx (heq.mpr (List.mem_append_left b hva))

/-! ## 6. Certificate Data: Main `valid8` Tree + 20 One-Way 6-Bit Cube Families -/

private noncomputable def mainTree_0 : ISTree := .B 19787 (.B 76 (.B 89 (.B 84 (.B 126 (.B 20 (.B 69 (.B 17971 (.B 86 (.B 87 (.B 124 (.B 12 (.B 79 (.B 13 (.B 82 (.B 7 (.I 454694678 (.B 33 (.B 31 (.I 1768449894 (.B 7452 (.I 2310 (.B 100 (.B 25442 (.I 7039518 (.B 85 (.I 32 (.B 83 (.I 6408 (.B 24 (.L 80) (.L 0))) (.B 24 (.L 80) (.L 0)))) (.I 83 (.B 24 (.L 80) (.L 0))))) (.B 6408 (.L 5591888) (.L 80))) (.I 6513176 (.B 6408 (.L 21843) (.L 0))))) (.I 24 (.B 6579042 (.L 461341990425) (.L 85))))) (.L 7233733545092974854)) (.I 31 (.B 7452 (.L 7233733286404098054) (.L 431164102936))))) (.L 33243539962155835971851786520)) (.L 32622142609030518286289999879)) (.I 31 (.B 82 (.B 7 (.I 29798870419718 (.B 32 (.B 30 (.I 25442 (.B 85 (.L 430052022280) (.L 6574872))) (.L 1344346376)) (.L 344153004296))) (.L 28256770784303112)) (.L 28256771660519431)))) (.L 129857577977171462790991902)) (.I 30 (.B 13 (.B 33 (.B 31 (.I 118104779155302 (.B 8 (.B 80 (.B 25 (.L 93811164059655) (.L 137927333895)) (.L 1431523919)) (.L 1347362841))) (.L 93811164059655)) (.L 23116266094729223)) (.L 23452927945416735)))) (.I 83 (.B 12 (.B 79 (.B 7 (.B 82 (.I 29798870419718 (.B 106 (.L 113689468559896) (.L 1734758430))) (.L 113689468559896)) (.L 29104503951348248)) (.L 113689451713104)) (.L 29950036696649502)))) (.I 5447437 (.B 12 (.B 79 (.B 7 (.B 82 (.I 29798870419718 (.B 32 (.B 30 (.I 25442 (.B 33 (.B 80 (.L 8152088) (.L 124)) (.L 25624))) (.L 31824)) (.L 5251358))) (.L 534260179480)) (.L 136770605961752)) (.L 534243332688)) (.L 90504878432286)))) (.I 5381644 (.B 22285 (.B 33 (.B 124 (.B 31 (.I 118104779155302 (.B 80 (.B 79 (.I 6151 (.B 83 (.L 5578012) (.L 85))) (.L 5578012)) (.L 5591887))) (.L 365560600583)) (.L 116992330911823)) (.L 35318004455431)) (.L 91604390060063)))) (.I 7949 (.B 86 (.B 12 (.B 79 (.B 82 (.B 7 (.I 29798870419718 (.B 6408 (.I 8148819 (.B 30 (.I 25442 (.B 80 (.L 25624) (.L 0))) (.L 80))) (.B 30 (.L 1684234776) (.L 80)))) (.L 35013275126551320)) (.L 8963398432397137927)) (.L 35012171135144528)) (.L 34998912487018270)) (.L 8959721596676677132)))) (.I 30 (.B 22098 (.B 7 (.B 79 (.B 12 (.I 29798870419718 (.B 6973286 (.I 1177755405 (.B 6408 (.L 5722960) (.L 80))) (.L 5249288))) (.L 22595183515864328)) (.L 5784366980061269000)) (.L 5058420999105350664)) (.L 1610870119878939839756)))) (.I 30 (.B 17971 (.B 33 (.B 22285 (.B 69 (.B 124 (.B 31 (.I 118104779155302 (.B 9 (.B 6938 (.L 94924449848332) (.L 5578012)) (.L 1431509786))) (.L 94924449848332)) (.L 29950036763955724)) (.L 29950036763955724)) (.L 136710206922508)) (.L 6293309141488176396)) (.L 8959724899536932108)))) (.I 96015171657485 (.B 20 (.B 22028 (.B 79 (.B 7 (.B 82 (.I 29798870419718 (.B 69 (.I 124 (.B 30 (.I 25442 (.B 80 (.L 25624) (.L 0))) (.L 80))) (.L 20510))) (.L 534260179480)) (.L 136770605961752)) (.L 534243332688)) (.L 533956939550)) (.L 534024166924)))) (.B 86 (.B 87 (.B 33 (.I 1768449894 (.B 79 (.B 82 (.I 454694678 (.B 7452 (.I 5441798 (.B 32 (.I 85 (.B 27498 (.I 25442 (.B 80 (.L 100) (.L 0))) (.L 80))) (.L 7039568))) (.L 1684234837))) (.L 110378014285084)) (.L 118104442229328))) (.L 474069960986699421321478)) (.L 121361910172473951044110598)) (.L 129857577977171462790991951))) (.I 85 (.B 20 (.B 12 (.B 7 (.B 86 (.B 79 (.B 7452 (.I 22355 (.B 82 (.I 29798870419718 (.B 30 (.I 25442 (.B 84 (.L 1679759373) (.L 100))) (.L 5250829))) (.L 110378010744845))) (.L 1851835727929690035990)) (.L 7161382372847394573)) (.L 6292463609245015565)) (.L 1851835789743799343117)) (.L 1611087140427938078221)) (.L 6293309141471333644)))) (.I 83 (.B 33 (.B 89 (.B 8275507 (.B 7949 (.B 69 (.L 129857577977171462804150793) (.L 29950036763876876)) (.L 136714552221196)) (.L 8959724894386261260)) (.L 6292970268484308233)) (.L 6278052094718643465)))) (.I 22098 (.B 8275507 (.B 69 (.B 124 (.B 13 (.B 33 (.B 87 (.B 31 (.B 89 (.I 118104779155302 (.B 76 (.B 84 (.I 1971212 (.B 83 (.I 7452 (.B 32 (.L 85) (.L 0))) (.L 85))) (.L 5578012)) (.L 1431510540))) (.L 93587825759244)) (.L 25144860753007628)) (.L 25145089175002636)) (.L 24579909395357196)) (.L 6437708008597167628)) (.L 29950036713152012)) (.L 29950036713152012)) (.I 96014515965196 (.B 20 (.L 31820) (.L 124)))))
private noncomputable def mainTree_1 : ISTree := .B 78 (.B 96 (.B 125 (.B 3 (.B 19 (.B 50 (.B 140 (.B 17457 (.B 139 (.B 4 (mainTree_0) (.I 94911484075532 (.B 33 (.B 89 (.B 8275507 (.B 22285 (.B 69 (.B 124 (.B 31 (.I 118104779155302 (.B 76 (.I 20 (.B 83 (.I 7452 (.B 32 (.L 85) (.L 0))) (.L 85))) (.L 21843))) (.L 1427971092)) (.L 457001292620)) (.L 457001292620)) (.L 2085833759)) (.I 1465065229 (.B 20 (.I 76 (.B 69 (.L 124) (.L 0))) (.L 124)))) (.L 96023981334285)) (.L 96015271075597)))) (.I 26470 (.B 5065476 (.B 20 (.B 76 (.B 86 (.B 12 (.B 79 (.B 82 (.B 7 (.I 29798870419718 (.B 27166 (.I 25442 (.B 6408 (.L 2086949656) (.L 25624))) (.L 8147792))) (.L 136770605962008)) (.L 35013275126274055)) (.L 136766293234256)) (.L 35019803207946014)) (.L 8965069621234179596)) (.L 35019816109743628)) (.L 35019816109743628)) (.L 8965072924097388044)))) (.B 5065476 (.B 76 (.B 86 (.B 139 (.B 7 (.I 80 (.B 82 (.B 103 (.I 1177755405 (.B 12 (.B 6408 (.I 8279891 (.B 79 (.L 136765098100998) (.L 31843))) (.L 425656256774)) (.L 543251977039))) (.L 27895817268955142)) (.L 597312731388447955296013))) (.L 597312731388460840197901)) (.L 2294846154952102316294)) (.L 39145430422016788326183275788)) (.L 152911837802459496538115340)) (.I 370765089804 (.B 139 (.B 103 (.I 138913305009933 (.B 69 (.L 124) (.L 0))) (.L 124)) (.L 31847))))) (.I 26437 (.B 7 (.B 79 (.B 5065476 (.B 20 (.B 22098 (.B 76 (.B 17457 (.I 6972958 (.B 12 (.I 29798870419718 (.B 83 (.L 5249288) (.L 80))) (.L 5249288))) (.L 22547792711452678)) (.L 29948854704740873)) (.L 116987716967948)) (.L 29948868482440716)) (.L 7666910331507842572)) (.L 7666910331508104716)) (.L 7666910331504826380)))) (.B 19716 (.B 20 (.B 86 (.B 106 (.B 139 (.B 140 (.I 1177755405 (.B 3079 (.I 454494470 (.B 17457 (.I 505026582 (.B 6408 (.I 32343 (.B 69 (.L 124) (.L 0))) (.L 69))) (.L 8289367))) (.L 543251973169))) (.L 83558052490546299405928454)) (.L 142170937136886351202310)) (.L 43411459427478855920875276294)) (.L 152911836645281691889110023)) (.L 152911836640474545381838089)) (.L 152911837798784847040154892))) (.I 6938 (.B 139 (.B 140 (.B 33 (.B 89 (.B 8275507 (.B 50 (.B 13 (.B 69 (.B 87 (.B 124 (.B 31 (.I 118104779155302 (.B 21257 (.L 365577444372) (.L 5578260))) (.L 365577444372)) (.L 29950036710134793)) (.L 136696446194697)) (.L 29950036710134793)) (.L 34998911628088329)) (.L 34998688272354569)) (.L 8959721376790613257)) (.L 6293027447433858313)) (.L 6292408422387420425)) (.L 7667209398449476617)) (.L 8965091697413198857)))) (.I 6921 (.B 33 (.B 89 (.B 139 (.B 140 (.B 7039336 (.B 84 (.B 32 (.B 102 (.B 85 (.B 106 (.B 103 (.I 138913305009933 (.B 7706 (.L 533973451825) (.L 8147788))) (.L 533973451825)) (.L 136783220973082)) (.L 24579909378513421)) (.L 35019889123794458)) (.L 29950036713152026)) (.L 29950036747176986)) (.L 7667209407294557210)) (.L 7667209398569475610)) (.L 8965091697416216090)) (.L 6293027640724822541)) (.L 6292456805211445773)))) (.I 50 (.B 19 (.B 3 (.B 7 (.B 106 (.B 139 (.B 19716 (.B 140 (.I 138913305009933 (.B 22028 (.I 6921 (.B 20 (.I 5894 (.B 17457 (.I 505026582 (.B 69 (.L 124) (.L 0))) (.L 124))) (.L 8134170))) (.L 8143921))) (.L 1274994697422236944646)) (.I 22028 (.B 140 (.I 138913305009933 (.B 7700 (.L 8143921) (.L 124))) (.L 4539441)))) (.L 2289565621476262283526)) (.L 658698506740356946987270)) (.L 152911837798784847040154892)) (.L 152911836645281691890027785)) (.L 39145430179961483617751010569)))) (.B 84 (.I 30 (.B 89 (.B 27496 (.B 28 (.B 33 (.B 3 (.B 102 (.B 19 (.B 32 (.I 69 (.B 35946 (.I 138913305009933 (.B 26 (.I 1447889924 (.B 32050 (.I 21067 (.B 20 (.L 76) (.L 0))) (.L 20))) (.L 8204820))) (.L 24297339943062532))) (.L 412438234480167999048708)) (.L 152916559012046040806855693)) (.L 663092882592588970134532)) (.L 597330308640804846901773)) (.L 105584188026923012353494020)) (.L 502458635198721175063556)) (.L 128629410610872620951014404)) (.L 412438234480167999048708))) (.L 507256091334004303481632))) (.B 89 (.B 84 (.B 105 (.B 27496 (.B 19 (.B 85 (.B 3 (.B 9 (.I 1447889924 (.B 102 (.B 103 (.B 139 (.B 106 (.B 140 (.I 2119643917 (.B 32050 (.L 136697304861489) (.L 31764))) (.L 357863017265)) (.L 602693323851)) (.L 136796106280011)) (.L 39261817869061195)) (.L 10051025460396182603))) (.L 9114577934830678285)) (.L 2333249474857821867273)) (.L 128634428415187786624863236)) (.L 2333331951316651740425)) (.L 32930413674432475540891569156)) (.L 2178648324260895544932674988346372)) (.L 8510346230311909269148776877131)) (.L 105584243801192036309994500))
private noncomputable def mainTree_2 : ISTree := .B 67 (.B 81 (.B 88 (.B 94 (.B 5 (.B 123 (mainTree_1) (.B 100 (.I 32050 (.B 7 (.B 19 (.B 22 (.B 78 (.B 96 (.I 124 (.B 3 (.B 106 (.B 19716 (.B 139 (.I 138913305009933 (.B 22028 (.I 6921 (.B 20 (.I 5894 (.B 17457 (.L 1972760) (.L 0))) (.L 7706))) (.L 17457))) (.L 8474048188582150)) (.I 22028 (.B 139 (.I 138913305009933 (.B 7700 (.L 17457) (.L 0))) (.L 17457)))) (.L 10024479619460565254)) (.L 596628106804155167477001))) (.L 39100695332771192883158780932)) (.L 597311866409126353243140)) (.L 2565434912273955790372947576555782)) (.L 39145430179961483617751010569)) (.L 152911837798784847040154892))) (.L 2565434912273955573916487151061254))) (.I 78 (.B 89 (.B 105 (.B 27496 (.B 85 (.B 19 (.B 102 (.B 103 (.B 3 (.B 9 (.I 1447889924 (.B 140 (.B 106 (.B 139 (.I 2119643917 (.B 8223538 (.I 21067 (.B 96 (.L 2085833777) (.L 76))) (.B 49 (.L 31764) (.L 124)))) (.L 136697304861489)) (.L 153366090107979)) (.L 456882539595))) (.L 2333331991053707915533)) (.L 597332989709749226376457)) (.L 168628223945587106777861124)) (.L 43168825643881408347159333892)) (.L 597332989709749224475913)) (.L 128634428415187786624863236)) (.I 27238 (.B 3 (.B 9 (.B 19 (.I 94911484070916 (.B 96 (.L 1733645132) (.L 76))) (.L 1733645076)) (.L 443813139475)) (.L 443813153801)))) (.I 30234819151942995 (.B 3 (.B 19 (.B 9 (.I 94911484070916 (.B 20 (.L 76) (.L 0))) (.L 76)) (.L 5129)) (.L 19465)))) (.L 105584243801192036309994500)))) (.I 96 (.B 140 (.B 33 (.B 84 (.B 28 (.B 89 (.B 3 (.B 26 (.B 27496 (.B 19 (.I 94911484070916 (.B 27238 (.I 22285 (.B 32 (.I 32307 (.B 19973 (.I 1178935070 (.B 20 (.L 76) (.L 0))) (.L 76))) (.L 4988702))) (.L 4998430))) (.L 2330578543302940693517)) (.I 27238 (.B 19 (.I 94911484070916 (.B 19973 (.L 4988958) (.L 76))) (.L 2104852)))) (.L 596628107085552817541901)) (.L 596628539732469147900429)) (.L 105584188026923008041749508)) (.L 8510345011626318343156664634372)) (.L 507256091334004320324683)) (.L 27029552134892291162779749380)) (.L 128629410610873905834757124)))) (.I 84 (.B 79 (.B 6 (.B 5910 (.B 80 (.B 33 (.B 9 (.B 87 (.B 3 (.B 27 (.B 89 (.I 1802135654 (.B 24670 (.I 26983 (.B 19 (.B 26 (.I 1448234315 (.B 7452 (.L 1431522892) (.L 85))) (.L 5591884)) (.L 1427971098))) (.L 94911500995659))) (.L 6944082586952879179)) (.L 129857577977171461881469459)) (.L 129857577977171462790585114)) (.L 1777685991100110425163)) (.L 33243539962155894474389789187)) (.L 1777685428150140160800)) (.L 129857577977171462787373577)) (.I 6938 (.B 33 (.B 87 (.B 89 (.I 118104779155302 (.B 7452 (.L 1431523337) (.L 85))) (.L 1431523337)) (.L 383683612681)) (.L 375059914761)))) (.I 23450500399044105 (.B 33 (.B 89 (.B 87 (.I 118104779155302 (.B 32 (.L 85) (.L 0))) (.L 85)) (.L 22357)) (.L 22304)))) (.L 129857577977171467119579728)))) (.I 6408 (.B 33 (.B 107 (.B 26984 (.B 32 (.B 12 (.B 106 (.B 79 (.I 454494470 (.B 102 (.B 140 (.B 98 (.B 103 (.B 139 (.I 1177755405 (.B 17457 (.I 6678 (.B 99 (.I 17694 (.B 50 (.L 80) (.L 0))) (.L 80))) (.L 25424))) (.L 1666204721)) (.L 598666658865)) (.L 7156296993270797837)) (.L 113594454645270)) (.L 39238698311621142))) (.L 7156297066622295821)) (.L 43452903896509843063828777222)) (.L 1481451855233349132045)) (.L 128634427967863355556104454)) (.I 6776400 (.B 12 (.B 79 (.I 29798870419718 (.B 25442 (.L 6955038) (.L 0))) (.L 6955038)) (.L 1783570462)))) (.L 2158286686494615095675341084428550)) (.L 120147926038109336294459654)))) (.I 17457 (.B 3 (.B 75 (.B 19716 (.B 76 (.B 82 (.B 86 (.B 103 (.B 7 (.B 125 (.B 140 (.I 1177755405 (.B 12 (.B 79 (.I 454494470 (.B 83 (.B 32343 (.I 5314824 (.B 50 (.I 80 (.B 69 (.L 99) (.L 0))) (.L 69))) (.L 25424)) (.L 2120439632))) (.L 542832546640)) (.L 89405369161992))) (.L 1499970329061475551238)) (.L 39100619625964138604627036422)) (.L 597330308640804846898444)) (.L 662631277930811805468678)) (.L 152737036022132362258091276)) (.L 39100695444180157614121749772)) (.L 152737091579381790430661900)) (.I 5653772 (.B 103 (.B 140 (.I 138913305009933 (.B 32050 (.L 5460556) (.L 0))) (.L 5460556)) (.L 2354270796)))) (.L 2562503176639199081523591479364612)) (.L 152737035731367534159138057)))
private noncomputable def mainTree_3 : ISTree := .B 65 (.B 109 (.B 52 (.B 54 (.B 58 (.B 111 (.B 115 (.B 122 (.B 32878 (.B 33906 (.B 108 (.B 138 (.B 90 (.B 118 (.B 17 (.B 42 (.B 117 (.B 15 (.B 91 (.B 119 (.B 92 (.B 116 (.B 61 (.B 71 (.B 72 (.B 135 (.B 60 (.B 74 (.B 16 (.B 1 (.B 43 (.B 62 (.B 18690 (.B 34437 (mainTree_2) (.L 1833312195054767835142)) (.L 2333331990980978750001)) (.L 629908054416717581256710)) (.L 162625967882777026991884294)) (.L 597332989694437970096689)) (.L 152917245361776120344752386)) (.L 2333331990993898311681)) (.L 2460501493720141924358)) (.L 9611634131118009096)) (.L 2591572279284201623553)) (.L 2591572279297103381264)) (.L 2499922084081907477256)) (.L 9765293045628484924)) (.L 2499926842733738016060)) (.L 2499926869070274299911)) (.L 2591577346950541296656)) (.L 663443805605516999607312)) (.L 2481480124918666892808)) (.L 639981499762085755366152)) (.L 2573139663952087683087)) (.L 163835263939093953373743624)) (.L 163835245490674279998048060)) (.L 1703683110265239834639)) (.L 2499927735721678089002)) (.B 108 (.B 138 (.I 34678 (.B 1 (.B 16 (.B 2 (.I 23111 (.B 17 (.B 43 (.B 117 (.B 15 (.I 8746044 (.B 119 (.L 396668586312) (.L 23368))) (.L 396668586312)) (.L 573234764616)) (.L 146748097772586)) (.L 396365736463))) (.L 37564111617080362)) (.L 6655012149473593103)) (.L 9616412651500947516))) (.L 1703683110265239834639)) (.L 2499927735721678089002))) (.B 138 (.B 108 (.I 23111 (.B 62 (.B 134 (.I 2273605234 (.B 16 (.B 17 (.B 43 (.B 117 (.B 15 (.I 8746044 (.B 119 (.I 6048329 (.B 42 (.I 72 (.B 61 (.L 91) (.L 0))) (.L 61))) (.L 23368))) (.L 396668586312)) (.L 573234764616)) (.L 146748097772586)) (.L 396365736463)) (.L 101547158095887))) (.L 37564111919925576)) (.L 9616412578469657916))) (.L 163835503968610102827297578)) (.L 160118261651288455855411215))) (.L 625721804608639070572559)) (.I 33906 (.B 122 (.B 1 (.B 138 (.I 8877942 (.B 108 (.B 2 (.I 2154715719 (.B 16 (.B 17 (.B 15 (.I 34164 (.B 91 (.B 72 (.L 1027353386) (.L 15676)) (.L 30024))) (.L 7678762)) (.L 1965763087)) (.L 1968916495))) (.L 146734290053930)) (.L 9619816820885957418))) (.L 9254434727610748943)) (.L 9765342717683194696)) (.L 9254434727610748943)))) (.B 62 (.B 122 (.B 108 (.B 134 (.I 8680306 (.B 138 (.I 8877942 (.B 1 (.B 2 (.I 2154715719 (.B 16 (.B 17 (.I 72 (.B 15 (.I 34164 (.B 61 (.I 91 (.B 60 (.L 117) (.L 0))) (.L 60))) (.L 30043))) (.L 7691023)) (.L 1968916495))) (.L 2239067227)) (.L 573201210184))) (.L 9254434727610748943))) (.L 2462673394429828155463)) (.L 41941889182057505963027348796)) (.L 160184800720135253326761999)) (.L 2462673106271562317116))) (.B 122 (.B 1 (.B 62 (.B 108 (.B 134 (.I 33906 (.B 2 (.I 551607224079 (.B 138 (.I 34678 (.B 74 (.B 23625 (.I 30579 (.B 72 (.I 17 (.B 111 (.I 11050 (.B 61 (.L 117) (.L 0))) (.L 117))) (.L 30063))) (.L 4008465)) (.L 1548306493))) (.L 1548372296))) (.L 9761400964164299281))) (.L 2369135571751955613455)) (.L 163830707815152043042941738)) (.L 606498706368500637056271)) (.L 2499855392151756687421)) (.L 625721877814209449314063))) (.I 32878 (.B 122 (.B 62 (.B 108 (.I 5916431 (.B 43 (.B 134 (.I 33906 (.B 138 (.I 34678 (.B 74 (.B 23625 (.I 30579 (.B 42 (.I 111 (.B 61 (.I 117 (.B 58 (.I 23312 (.B 17 (.L 72) (.L 0))) (.L 72))) (.L 18490))) (.L 7682577))) (.B 23312 (.L 1027222033) (.L 72))) (.I 23625 (.B 23312 (.L 4734266) (.L 72))))) (.L 101547158095888))) (.L 101547158095888)) (.I 3811857 (.B 134 (.I 149003009684338 (.B 61 (.L 117) (.L 0))) (.L 117))))) (.L 639963053602008228047658)) (.L 1703606547967750519311)) (.L 625481997217155823112207)))) (.L 10736809267373804292862482197290)) (.I 108 (.B 89 (.B 33 (.B 461040000284 (.I 8417134 (.B 122 (.B 134 (.B 138 (.B 62 (.I 149003009684338 (.B 14902 (.L 2238987580) (.L 117))) (.L 2238987580)) (.L 568872548918)) (.L 8746356)) (.L 568872548918))) (.L 0)) (.L 1478499612)) (.L 5774620)))) (.I 138 (.B 19 (.B 3 (.B 405040548613 (.I 8679994 (.B 2 (.B 52 (.B 28012 (.B 1 (.I 141211449374223 (.B 29551 (.L 1548372296) (.L 72))) (.L 1548372296)) (.L 551692496438)) (.L 551692496438)) (.L 7565073))) (.L 0)) (.L 1582189573)) (.L 6180357)))
private noncomputable def mainTree_4 : ISTree := .B 59 (.B 64 (.B 34 (.B 66 (.B 112 (.B 136 (.B 36 (.B 38 (.B 56 (.B 121 (.B 129 (.B 137 (mainTree_3) (.L 39747499220566057750189717007)) (.B 52 (.B 28012 (.B 2 (.B 60 (.B 65 (.B 1 (.I 2154715719 (.B 34164 (.I 13839 (.B 117 (.B 15933 (.B 111 (.L 38663618967455760) (.L 2304460816)) (.L 396383307834)) (.L 577393870864))) (.L 147731226708296))) (.L 9693281713002269000)) (.L 42554710014354610578381223439)) (.L 41316798641458140739652763197)) (.L 37564111617146172)) (.L 9619816826003143996)) (.L 37858888748251702))) (.B 3 (.B 4 (.B 413895234309 (.I 111 (.B 1 (.B 2 (.I 8416822 (.B 52 (.B 28012 (.I 5916431 (.B 35201 (.I 2222617458 (.B 58 (.L 5982224) (.L 72))) (.L 5982224))) (.L 568990069306)) (.L 568990069306))) (.L 37289333184205072)) (.L 37289333184219152))) (.L 137)) (.L 590027297797)) (.L 2304794117))) (.I 52 (.B 33 (.B 89 (.B 452453553181 (.I 2154707510 (.B 137 (.B 62 (.B 122 (.B 121 (.B 129 (.B 134 (.I 8680306 (.B 35393 (.I 8877942 (.B 111 (.L 7678762) (.L 117))) (.L 111))) (.L 7678762)) (.L 8811887)) (.L 2222158447)) (.L 568973292143)) (.L 8482621)) (.L 8485231))) (.L 0)) (.L 1481987101)) (.L 5788701)))) (.B 122 (.B 121 (.B 137 (.B 138 (.B 65 (.B 56 (.B 109 (.B 134 (.B 129 (.B 62 (.I 2273605234 (.B 74 (.B 23625 (.I 30579 (.B 17 (.B 18433 (.L 37563978253806082) (.L 573184097596)) (.L 503487080962))) (.L 146734290053634)) (.L 9616412574157192193))) (.L 2461801620088232426497)) (.L 630221214742587518041089)) (.L 9620098218772219905)) (.L 163835503968610108014804284)) (.L 639963053602008228047658)) (.L 9543792034478307841)) (.L 2443210760826447280641)) (.L 9321407007355386369)) (.L 37281632255348994)) (.L 9545787820518019330))) (.B 33 (.B 105 (.B 21844 (.B 5855261 (.I 38 (.B 137 (.B 122 (.B 121 (.B 138 (.B 65 (.B 134 (.B 129 (.B 62 (.I 149003009684338 (.B 56 (.L 146735132130620) (.L 1966746410))) (.L 146735132130620)) (.L 37564193825504572)) (.L 146791067840365)) (.L 145631376010554)) (.L 37281632258703674)) (.L 145631376010554)) (.L 37288233673911610)) (.L 556088126778))) (.L 109)) (.L 1498953757)) (.L 379388704797)) (.L 1481914397))) (.L 649353095669601975472143)) (.L 564146790778720576499052)) (.B 75 (.B 76 (.B 78 (.I 137 (.B 3 (.B 6165253 (.I 129 (.B 2 (.B 36 (.B 112 (.I 58 (.B 108 (.B 109 (.B 52 (.B 56 (.B 1 (.L 155263668830336163086677519) (.L 101474126807334)) (.L 551793159734)) (.L 141259048892470)) (.L 551793159734)) (.L 141259048906038))) (.L 521560550764)) (.L 586149410854)) (.L 149929812698641))) (.L 34937)) (.L 2289655301))) (.L 585696875269)) (.L 149938621187331)) (.L 149938621923589))) (.B 107 (.B 32 (.B 28 (.I 36 (.B 33 (.B 5855261 (.I 38 (.B 134 (.B 138 (.B 136 (.I 111 (.B 35138 (.B 65 (.B 122 (.B 121 (.B 62 (.L 163835503968610108014673212) (.L 146791050591548)) (.L 568872561978)) (.L 145657162788154)) (.L 568872561978)) (.L 2172219501))) (.L 151189178169912)) (.L 37281632258703674)) (.L 146791067840365))) (.L 28781)) (.L 1886214173))) (.L 482870908957)) (.L 123614932311324)) (.L 123614932245788))) (.I 137 (.B 3 (.B 6165253 (.I 129 (.B 108 (.B 112 (.B 9250 (.B 109 (.B 52 (.B 56 (.B 2 (.B 38 (.B 1 (.I 2153395727 (.B 136 (.I 28231 (.B 121 (.B 23312 (.I 4342074 (.B 111 (.L 1548372296) (.L 72))) (.L 1548372296)) (.L 1867006522))) (.L 396248562193))) (.L 25977376462750010)) (.L 6650208374464002561)) (.L 38382036464576017)) (.L 36162316517128758)) (.L 9257553028384962614)) (.L 36162316517128758)) (.L 150054383532070)) (.L 34180987233903650)) (.L 9257553029106907702))) (.L 8943938)) (.L 586151772677)))) (.B 1 (.B 34 (.B 112 (.I 58 (.B 36 (.B 109 (.B 108 (.B 43 (.B 117 (.B 2 (.B 136 (.B 52 (.B 42 (.I 129 (.B 56 (.B 121 (.B 38 (.I 141211449374223 (.B 134 (.B 15933 (.I 2302820672 (.B 111 (.I 23625 (.B 17 (.L 19016) (.L 0))) (.L 72))) (.L 1548372296)) (.L 1548372296))) (.L 9897867759658877248)) (.L 166229355737351256249742863)) (.L 9908052699713257526))) (.L 155263668830336158640453135)) (.L 649353095691678311790646)) (.L 166234390401440063400841487)) (.L 2537040182598994765329)) (.L 635185993427134299190799)) (.L 635166753745979054887183)) (.L 2536535530045618405430)) (.L 649353095691679016566838)) (.L 9910313337831307302))) (.L 2536533548716336883236)) (.L 649482294908112590087716)) (.L 166233725016838243952376358))
private noncomputable def mainTree_5 : ISTree := .B 53 (.B 35 (.B 37 (.B 39 (.B 55 (mainTree_4) (.I 129 (.B 108 (.B 112 (.B 9250 (.B 109 (.B 52 (.B 56 (.B 117 (.B 15933 (.B 2 (.B 38 (.B 1 (.I 2153395727 (.B 136 (.I 28231 (.B 121 (.B 23312 (.I 15162 (.B 134 (.I 2302820672 (.B 111 (.I 23625 (.B 17 (.L 19016) (.L 0))) (.L 72))) (.L 1548372296))) (.B 111 (.I 23625 (.B 17 (.L 2303346752) (.L 35136))) (.L 8996928))) (.I 9006912 (.B 23312 (.L 1212300090) (.L 72))))) (.L 9897858929071438353))) (.L 648666661497004179340090)) (.L 166058665343233069911063041)) (.L 649479613294909972948497)) (.I 15162 (.B 2 (.L 606498706368500637054479) (.L 1548297745)))) (.L 162602578278507368607790607)) (.L 649334141728408045566518)) (.L 166229540282472459665029174)) (.L 649334141728408045566518)) (.L 2537037902203187771430)) (.L 649204293332614559179810)) (.L 166229540282519747338910262)))) (.I 38 (.B 138 (.B 122 (.B 136 (.B 8995392 (.B 65 (.B 121 (.B 55 (.B 17 (.B 59 (.B 112 (.B 134 (.B 129 (.B 18433 (.B 62 (.I 149003009684338 (.B 56 (.B 27938 (.B 58 (.I 34164 (.B 111 (.I 11050 (.B 117 (.L 4013092) (.L 36))) (.L 4013092))) (.L 1965763108)) (.L 146735128984612)) (.L 503487080996))) (.L 9616433619312321570)) (.L 163835503968610108014804284)) (.L 2461807006548267639842)) (.L 9620099421986169890)) (.L 564146790778720576414754)) (.L 9692156998844228642)) (.L 163830541722114106380200450)) (.L 2481192191704124040226)) (.L 9327077343219885090)) (.L 9544097858227676194)) (.I 2171550519 (.B 18433 (.B 4354 (.I 9250 (.B 65 (.L 7958637) (.L 27962))) (.L 31034)) (.L 31034)))) (.L 166234259393408026273063970)) (.L 2443721682053471282210)) (.L 2443289051706403988514)))) (.I 36 (.B 33 (.B 5855261 (.I 10022 (.B 138 (.B 122 (.B 136 (.B 8995392 (.B 65 (.B 121 (.B 55 (.B 59 (.B 134 (.B 129 (.B 62 (.I 2004251506 (.B 112 (.I 34692 (.B 56 (.B 11050 (.I 7302434 (.B 58 (.I 34164 (.B 117 (.L 15676) (.L 0))) (.L 117))) (.L 2238987580)) (.I 58 (.B 28450 (.L 7678762) (.L 117))))) (.L 504464633122))) (.L 37564193825438754)) (.L 9616433619329170466)) (.L 37578513367133474)) (.L 37859988276735266)) (.L 9692156998844234530)) (.L 36433895871952674)) (.L 37281632258701858)) (.I 555916932898 (.B 65 (.I 121 (.B 56 (.L 28781) (.L 112))) (.L 27962)))) (.L 649352575755500102629154)) (.L 9545787820521372194)) (.L 9544097858228140578))) (.L 7367970)) (.L 482870829597)))) (.B 138 (.B 16 (.B 122 (.B 136 (.I 111 (.B 62 (.B 60 (.B 91 (.I 10022 (.B 134 (.B 133 (.B 116 (.B 112 (.I 58 (.B 8995392 (.B 18433 (.B 8469303 (.I 8680306 (.B 65 (.B 4354 (.I 2434082 (.B 121 (.I 8877942 (.B 56 (.I 109 (.B 61 (.L 117) (.L 0))) (.L 117))) (.L 109))) (.L 2272753269)) (.L 1831150626))) (.L 521522193442)) (.L 38144770479321970)) (.I 8469303 (.B 18433 (.B 4354 (.I 2434082 (.B 56 (.I 109 (.B 65 (.L 121) (.L 0))) (.L 121))) (.L 121)) (.L 121))))) (.I 2434082 (.B 30582 (.L 9908334165361703735) (.L 1970500205)))) (.B 2 (.B 129 (.I 2004251506 (.B 18433 (.L 38144761733129250) (.L 8881269))) (.L 129125727937570)) (.L 38144770479321970))) (.I 116 (.B 2 (.B 129 (.I 149003009684338 (.B 18433 (.I 1831150626 (.B 61 (.L 117) (.L 0))) (.L 117))) (.L 504342324258)) (.L 38144770479321970)))) (.L 2388092369309456999458))) (.L 163835503968611211838375937)) (.I 34164 (.B 91 (.I 4007718 (.B 2 (.B 129 (.L 639963053599804824560674) (.L 1831150626)) (.L 149003009684338))) (.L 9765061242672793601)))) (.L 156467298196092689318224930))) (.B 91 (.I 3811110 (.B 1 (.B 132 (.I 151188255292215 (.B 4354 (.L 520633000994) (.L 121))) (.L 520633000994)) (.L 38704429611891511))) (.L 38704429577736450))) (.L 40998846503694411264388572194)) (.L 163830541722114107272532226)) (.L 40991588170913508311515341858))) (.B 104 (.B 32 (.B 105 (.B 107 (.B 85 (.B 28 (.B 84 (.B 33 (.B 5855261 (.B 62 (.B 122 (.B 138 (.B 52 (.B 16960 (.B 54 (.B 108 (.I 43044785365794 (.B 15159 (.I 29554 (.B 65 (.I 30582 (.B 112 (.I 2273590586 (.B 56 (.L 109) (.L 0))) (.L 109))) (.L 8678714))) (.L 7160122))) (.L 2499855678124237602106)) (.L 639963053599804829220154)) (.L 132080960712146078549680930)) (.L 639963053599804020635702)) (.L 40991588130847494806557696802)) (.L 160123391134131806718403362)) (.L 132062071246214599968826146)) (.L 482867487778)) (.L 31645422739268125)) (.L 123529034478621)) (.L 123615271540765)) (.L 31644328381390108)) (.L 31644324036091164)) (.L 8100967856865549596)) (.L 8100967929930325276)) (.L 2073847790062183652636))
private noncomputable def mainTree_6 : ISTree := .B 45 (.B 57 (.B 63 (.B 113 (.B 47 (mainTree_5) (.B 77 (.B 4 (.B 20 (.B 75 (.B 76 (.B 78 (.B 96 (.B 3 (.B 6165253 (.B 1 (.B 53 (.B 52 (.B 108 (.B 122 (.B 9506 (.B 115 (.B 138 (.I 151188255292215 (.B 10019 (.I 32822 (.B 109 (.I 23055 (.B 136 (.I 1869498439 (.B 65 (.L 121) (.L 0))) (.L 121))) (.L 7958382))) (.L 7958381))) (.L 2369212695886950381071)) (.L 654055787331897989871119)) (.L 166234262648673854333331235)) (.L 606703283828604258432527)) (.L 42556004479249877129236264758)) (.L 166234392497069647818602294)) (.L 515960133564775199482658)) (.L 166234262638259280195036963)) (.L 590700167744)) (.L 38712126663180293)) (.L 151219244765957)) (.L 152318336963333)) (.L 38993494266479875)) (.L 38993494266498053)) (.L 38993494266497797)) (.L 9982334532223519493)) (.L 2555477640249220990212))) (.B 107 (.B 32 (.B 28 (.B 33 (.B 5855261 (.B 122 (.B 47 (.I 112 (.B 11050 (.B 62 (.B 52 (.B 134 (.B 116 (.B 30582 (.B 108 (.B 110 (.I 43044785365794 (.B 29554 (.I 15159 (.B 53 (.I 33135 (.B 117 (.I 2306425408 (.B 56 (.L 109) (.L 0))) (.L 109))) (.L 7160384))) (.L 7958381))) (.L 2536533548716336888631)) (.L 649352588472666472594231)) (.L 141989503998382780985910050)) (.L 9464812559860373274522240164642)) (.L 40065536785490050260639425314)) (.L 649352588472481755117623)) (.L 156477628371911945239143202)) (.L 564146790778719363802404))) (.L 10894328636943489717589195957026)) (.L 37587253081481935821270688546)) (.L 123614345372706)) (.L 8101228289989026333)) (.L 31645509514442013)) (.L 8101250430813674780)) (.L 8101250430813609244))) (.B 75 (.B 76 (.B 78 (.B 3 (.B 6165253 (.B 52 (.B 53 (.I 136 (.B 23312 (.B 1 (.B 2 (.B 92 (.B 122 (.B 23055 (.B 132 (.B 138 (.I 151188255292215 (.B 32822 (.I 10019 (.B 17 (.I 9506 (.B 47 (.I 976758308 (.B 65 (.L 121) (.L 0))) (.L 121))) (.L 7944742))) (.L 7944760))) (.L 1203233510888801837858)) (.L 652889808146899841327906)) (.L 166234392484352666166048273)) (.L 625588626917809704936226)) (.L 10894336999461248826980475212047)) (.L 42555970404712454721341104913)) (.L 166234259393408026255238691)) (.L 649353095668390813896975))) (.L 5249252902525873441927042704162)) (.L 42564471812189012452286412598)) (.L 151219242942511)) (.L 9910304425774165765)) (.L 38993485187977989)) (.L 9982332264260764931)) (.L 9982332264446504709))) (.B 105 (.B 85 (.B 84 (.B 33 (.B 5855261 (.B 47 (.B 138 (.B 63 (.B 122 (.B 16960 (.B 65 (.B 52 (.B 54 (.B 55 (.B 108 (.I 656811300 (.B 15931 (.I 2004251506 (.B 11050 (.I 3482402 (.B 29040 (.I 2273590586 (.B 56 (.L 109) (.L 0))) (.L 109))) (.L 582039190072))) (.L 124727682474786))) (.L 639963053599804826139189)) (.L 35107721687519955861576622882)) (.L 163830541721550031196662570)) (.L 41940618680716756296381377322)) (.L 40991588130341684273408647970)) (.I 3880757 (.B 52 (.B 54 (.B 108 (.I 43044785365794 (.B 16698 (.L 7434349) (.L 109))) (.L 7434349)) (.L 1835811130)) (.L 1094334518)))) (.L 35729129374207890123330429730)) (.L 1343808743046623605075076429652770)) (.L 10493846561496962612232267768610)) (.L 137124577676548496383353634)) (.L 31930286713676834)) (.L 2092583308619168358941)) (.L 31623432826598429)) (.L 8095598923918685213)) (.L 8095314150407091229))) (.B 4 (.B 20 (.B 96 (.B 3 (.B 6165253 (.B 14645 (.B 108 (.B 113 (.B 52 (.B 9506 (.B 109 (.B 39 (.B 115 (.B 122 (.B 138 (.I 2306949175 (.B 8961 (.I 2153395727 (.B 23312 (.I 4340527 (.B 34879 (.I 1869498439 (.B 65 (.L 121) (.L 0))) (.L 121))) (.L 521560541255))) (.L 133518860630831))) (.L 606518450147059297562383)) (.L 155315966795740776725090319)) (.L 39762143669010221798448828431)) (.L 42555971235394375729929986817)) (.L 42556004479249829841562187311)) (.I 3090211 (.B 115 (.B 122 (.B 138 (.I 151188255292215 (.B 34879 (.L 7958381) (.L 121))) (.L 7302465)) (.L 7958381)) (.L 2054778733)))) (.L 42556004479249829841562187311)) (.L 2788948131057533367702868558422818)) (.L 10894337146687968545084483778095)) (.L 137124577676548470613549858)) (.L 38712126193286959)) (.L 2537037932998187495173)) (.L 38712126661923589)) (.L 9910304434832741125)) (.L 9910304434832741381))
private noncomputable def mainTree_7 : ISTree := .B 95 (.B 120 (.B 130 (.B 18 (.B 41 (mainTree_6) (.I 43 (.B 80 (.B 6 (.B 81 (.B 22 (.B 24 (.B 100 (.I 42 (.B 7 (.B 6442760 (.B 2 (.B 15 (.B 23111 (.B 17 (.B 54 (.B 59 (.B 52 (.B 128 (.B 134 (.I 2004251506 (.B 108 (.B 110 (.I 656811300 (.B 133 (.B 29040 (.I 34692 (.B 116 (.I 14904 (.B 57 (.L 117) (.L 0))) (.L 117))) (.L 30068)) (.L 2273604980))) (.L 582060635508)) (.L 149007522690158))) (.L 8463514326243091748)) (.L 163835503968611211838385772)) (.L 163830707815152043042945592)) (.L 2480326374438363079972)) (.L 41940661200678923018994071604)) (.L 163830707815152043042945590)) (.I 8418670 (.B 59 (.B 134 (.I 149003009684338 (.B 34164 (.L 3814929) (.L 0))) (.L 3814929)) (.L 2251961873)))) (.L 2748623172447693898972933167658513)) (.L 163835503968611211838367526)) (.L 149007304652148)) (.L 9765342717683196424))) (.L 38145869972899847)) (.L 37864386389477383)) (.L 37864386389481480)) (.L 38145869972918024)) (.L 37864313068197384)) (.L 37864304192915462)))) (.B 69 (.B 67 (.B 70 (.B 126 (.B 123 (.B 124 (.B 139 (.B 9207108 (.B 41 (.I 23312 (.B 134 (.B 119 (.B 34678 (.B 117 (.B 35 (.B 115 (.B 2 (.I 2153395727 (.B 114 (.B 122 (.B 73 (.B 132 (.B 138 (.I 2306949175 (.B 34879 (.I 28231 (.B 92 (.I 31087 (.B 17 (.L 45) (.L 0))) (.L 17))) (.L 30993))) (.L 1869498129)) (.L 594574984977)) (.L 9908321997803239185)) (.L 145657095407377)) (.L 37289358904936209))) (.L 9910313337797687057)) (.L 41007342170341095398364811535)) (.L 2537040214476207886594)) (.L 160184800720437619006509327)) (.I 8679953 (.B 35 (.B 2 (.I 141211449374223 (.B 23625 (.L 7697263) (.L 0))) (.L 7697263)) (.L 1970499330)))) (.L 2748623171234008746485267960303887)) (.L 156558059938605549705629967))) (.L 2748623172447693898972933167386895)) (.L 6655012145141452815)) (.L 591999493467862719336463)) (.L 10051291413105152015)) (.L 10051326597477240847)) (.L 9042237706457911311)) (.L 9114578089819770882)) (.L 10123328107832217615)) (.L 9114521787009536002))) (.I 112 (.B 32 (.B 107 (.B 105 (.B 85 (.I 113 (.B 33 (.B 5855261 (.B 122 (.B 137 (.B 16960 (.B 121 (.B 53 (.B 55 (.B 129 (.B 52 (.B 62 (.B 110 (.I 656811300 (.B 59 (.B 134 (.I 2004251506 (.B 111 (.B 8994 (.I 2828841 (.B 57 (.I 117 (.B 56 (.L 116) (.L 0))) (.L 56))) (.L 30068)) (.L 1970545442))) (.L 504460159529)) (.L 147838011648553))) (.L 2203698401479372778025)) (.L 2051855795873479140130)) (.L 564146790496127981136425)) (.L 162550628562651931379770146)) (.L 41627497315524817994626900770)) (.L 36971914594652032336595788578)) (.L 156476705818535477647778594)) (.I 3881015 (.B 110 (.B 52 (.I 43044785365794 (.B 14645 (.L 8485231) (.L 0))) (.L 8485231)) (.L 2172219188)))) (.L 2626051879463809596959609000829730)) (.L 146825207261923123919069986)) (.L 62913572578338)) (.L 6357174149917712925))) (.L 25148275706639389)) (.L 24863502195045405)) (.L 115828107588637)) (.L 124705855321117)))) (.B 75 (.B 76 (.B 4 (.B 20 (.B 3 (.B 6165253 (.B 130 (.I 34879 (.B 52 (.B 36 (.B 9506 (.B 56 (.B 38 (.B 39 (.B 47 (.B 1 (.B 122 (.B 132 (.I 2306949175 (.B 2 (.B 35 (.I 2153395727 (.B 58 (.B 16955 (.I 5968400 (.B 45 (.I 17 (.B 92 (.L 121) (.L 0))) (.L 121))) (.L 30993)) (.L 2034383633))) (.L 521220723216)) (.L 133325368468241))) (.L 2369927923724570398735)) (.L 625722303662517738606607)) (.L 2536533499044922275619)) (.L 42556004477724233247225163023)) (.L 166234259393408013236511489)) (.L 42555970404712454721340903682)) (.L 166234259393408026255238691)) (.I 7939875 (.B 132 (.B 122 (.I 151188255292215 (.B 12077 (.L 3815462) (.L 0))) (.L 3815462)) (.L 2050635814)))) (.L 2788948076443235432916882160952098)) (.L 166234392484352666166114102))) (.L 2788948076443235288502622610531106)) (.L 9910304305481461549)) (.L 649481710847535998774533)) (.L 9910304425454146309)) (.L 9910304425454146565)) (.L 38415142038209795)) (.L 38415142257372933))) (.B 65 (.B 137 (.B 66 (.B 121 (.B 120 (.B 122 (.B 9078831 (.B 67 (.I 24670 (.B 140 (.B 70 (.B 32307 (.B 69 (.B 5 (.B 3 (.B 13 (.B 26 (.I 1448234315 (.B 31 (.B 33 (.B 87 (.B 89 (.I 1802135654 (.B 22612 (.I 3076 (.B 78 (.I 8222 (.B 28 (.L 76) (.L 0))) (.L 76))) (.L 20044))) (.L 1481920076)) (.L 383734009420)) (.L 95984467971076)) (.L 24572028130298884))) (.L 7740113698367491104)) (.L 27029552134892292266604235780)) (.L 1981469106782077722650)) (.L 33243535201665307136798428164)) (.L 105584188026923008041749508)) (.I 5721101 (.B 26 (.B 3 (.I 94911484070916 (.B 19973 (.L 4529950) (.L 0))) (.L 4529950)) (.L 1159667203)))) (.L 2562503175406642910391594228976644)) (.L 128629410610873905834757124))) (.L 2562503175406642910692946331110404)) (.L 6944073769351316740)) (.L 644019524555225688900868)) (.L 9834276418088797444)) (.L 38415254227453188)) (.L 38412943234903813)) (.L 9834023607572825347)) (.L 9982332264447160069))
private noncomputable def mainTree_8 : ISTree := .B 11 (.B 21 (.B 46 (.B 127 (.B 14 (mainTree_7) (.B 36 (.B 56 (.B 34 (.B 109 (.B 130 (.B 52 (.B 7367733 (.B 81 (.I 22612 (.B 79 (.B 6 (.B 5910 (.B 80 (.B 9 (.B 27 (.B 29 (.B 19 (.B 33 (.B 87 (.I 1802135654 (.B 3 (.B 26 (.I 1448234315 (.B 83 (.B 26983 (.I 6315870 (.B 28 (.I 76 (.B 32 (.L 78) (.L 0))) (.L 32))) (.L 20044)) (.L 1768377932))) (.L 413916875808)) (.L 105962720206874))) (.L 1777759456069031906379)) (.L 455106421039562371124000)) (.L 1981469390520801303578)) (.L 33243539962155895569626374172)) (.L 129857577977171234248202771)) (.L 33243539962155892244563565059)) (.L 129857577977171453341800969)) (.I 2104090 (.B 87 (.B 33 (.I 118104779155302 (.B 7452 (.L 5459977) (.L 0))) (.L 5459977)) (.L 1397760265)))) (.L 2178648634959848555265617707865609)) (.L 129857577977171467085959200))) (.L 2178648634959848325576534808463622)) (.L 7739832163190709532)) (.L 530886443115177438092572)) (.L 8100684182326616093)) (.L 8100967856325270812)) (.L 8101249331301981468)) (.L 36715344726144029)) (.L 9399109420755067165))) (.B 85 (.B 105 (.B 107 (.B 14 (.B 32 (.B 33 (.B 5855261 (.B 60 (.I 14645 (.B 62 (.B 135 (.B 30582 (.B 61 (.B 54 (.B 132 (.B 108 (.I 656745250 (.B 114 (.B 138 (.B 112 (.B 115 (.B 122 (.I 1111505719 (.B 12077 (.I 9764 (.B 113 (.I 16698 (.B 63 (.L 109) (.L 0))) (.L 109))) (.L 29037))) (.L 1902978596)) (.L 525888988708)) (.L 8173261742386128420)) (.L 126913082959396)) (.L 34466878213400100))) (.L 8173261742386130733)) (.L 42848498189775565218906383138)) (.L 2018495973283027431213)) (.L 160123391134131806718403362)) (.I 7565933 (.B 54 (.B 108 (.I 43044785365794 (.B 29040 (.L 8666426) (.L 0))) (.L 8666426)) (.L 2221686074)))) (.L 2686742877819211012568137158894370)) (.L 137139537624560748089058082))) (.L 2748620385859456800229828176651042)) (.L 8174153416149640226)) (.L 535701327010973882786333)) (.L 8174153635781222685)) (.L 8101250430813675549)) (.L 8174153635781222429)) (.L 8100967856325270798)) (.L 31644397099103517))) (.B 20 (.B 4 (.B 75 (.B 76 (.B 95 (.B 3 (.B 6165253 (.B 74 (.I 12077 (.B 1 (.B 71 (.B 23055 (.B 72 (.B 110 (.B 115 (.B 128 (.B 52 (.B 136 (.B 138 (.I 1111505719 (.B 54 (.B 108 (.I 656745250 (.B 111 (.B 35201 (.I 8337717 (.B 63 (.I 109 (.B 65 (.L 113) (.L 0))) (.L 65))) (.L 29037)) (.L 2306961773))) (.L 590582214509)) (.L 140107944376629))) (.L 2350609133885186188066)) (.L 42555710656110279816563204898)) (.L 649482279425889443460918)) (.L 166234078036836458564368182)) (.L 654037183769896225678114)) (.L 42556004294637710970816509750)) (.L 166234391776163849656022838)) (.I 8405302 (.B 115 (.B 138 (.I 151188255292215 (.B 34879 (.L 7302728) (.L 0))) (.L 7302728)) (.L 2322558536)))) (.L 2788950297457767783901133914191375)) (.L 166234075358882426248439587))) (.L 2788950296154062521178191025354255)) (.L 9910243828046966573)) (.L 649479757410098115194117)) (.L 9910274618683229443)) (.L 9982333432491869443)) (.L 9982333432677609221)) (.L 9982333432678264581)) (.L 38993484885857029))) (.I 5 (.B 65 (.B 46 (.B 66 (.B 137 (.B 120 (.B 121 (.I 78 (.B 122 (.B 9078831 (.B 89 (.B 105 (.B 27496 (.B 85 (.B 94 (.B 102 (.B 103 (.B 9 (.B 19 (.I 1447889924 (.B 140 (.B 106 (.B 139 (.I 2119643917 (.B 83 (.B 21067 (.I 8223538 (.B 49 (.I 20 (.B 96 (.L 124) (.L 0))) (.L 124))) (.L 31764)) (.L 2085767985))) (.L 533973846833)) (.L 153371075621396)) (.L 456882539284))) (.L 2333331991053707908109)) (.L 597332989709749224477453)) (.L 168628223945587106757479428)) (.L 43168825643881408347138952196)) (.L 39111580554406962025317862404)) (.L 128634428415187786604481540)) (.I 6972948 (.B 9 (.B 19 (.I 94911484070916 (.B 24670 (.L 6772051) (.L 0))) (.L 6772051)) (.L 1733645075)))) (.L 2178648324260895544932674967964676)) (.L 116502392219247580359232516)) (.L 105958139958276)) (.L 9826958072989291524))) (.L 38415151148241939)) (.L 38415258522424324)) (.L 38414154715829267)) (.L 38712127101218579)) (.L 38993485355750404)) (.L 38712010228051475)))) (.B 109 (.B 34 (.B 127 (.B 36 (.B 56 (.B 130 (.B 52 (.B 7367733 (.B 21 (.I 7452 (.B 19 (.B 4 (.B 19787 (.B 20 (.B 12 (.B 31 (.B 86 (.B 7 (.B 89 (.I 1768449894 (.B 79 (.B 88 (.B 82 (.I 454694678 (.B 30 (.B 27498 (.I 6579042 (.B 25 (.I 85 (.B 24 (.L 84) (.L 0))) (.L 24))) (.L 21844)) (.L 1802130712))) (.L 431164118356)) (.L 7740092729309927190)) (.L 118104492692562))) (.L 1851835787548147980054)) (.L 497774392837990086169112)) (.L 129857577977171475709579855)) (.L 474069962739325301430038)) (.L 33243539962155895582592210951)) (.L 129857577977171467119500812)) (.I 5657938 (.B 31 (.B 89 (.I 118104779155302 (.B 22612 (.L 1971212) (.L 0))) (.L 1971212)) (.L 1495143436)))) (.L 2178648634959848772900965857498124)) (.L 129857577977171475709565722))) (.L 2178648634959848772900965856840708)) (.L 7739832163210894620)) (.L 530886443115182254529820)) (.L 8100684182863557661)) (.L 9399128250429813789)) (.L 9399128250430010653)) (.L 8100967929930396957)) (.L 9399110657757226013)) (.L 9182937875591995933))
private noncomputable def mainTree_9 : ISTree := .B 48 (.B 101 (.B 40 (.B 93 (.B 44 (.B 131 (mainTree_8) (.B 32 (.B 105 (.B 107 (.I 57 (.B 85 (.I 113 (.B 33 (.B 5855261 (.B 41 (.B 11050 (.I 53 (.B 46 (.B 12077 (.I 112 (.B 52 (.B 108 (.I 43044785365794 (.B 62 (.B 122 (.B 1111505719 (.I 2004251506 (.B 33336 (.L 32621) (.L 0))) (.B 33336 (.L 32621) (.L 0))) (.L 2138272365)) (.L 2137865015))) (.L 140151065113197)) (.L 143449599996472))) (.L 601756012309192361976610)) (.L 39436682022695239465019188002))) (.L 157724503195998826403341604)) (.L 10336633041452979091584655435044)) (.L 35870936387626018)) (.L 2350837725651102081565))) (.L 9399110657757230109))) (.L 9183244730456618269)) (.L 2406172043616684684317)) (.L 2350910650997215343901))) (.B 4 (.B 20 (.B 75 (.B 76 (.I 45 (.B 3 (.B 6165253 (.B 131 (.I 63 (.B 18 (.B 23312 (.I 47 (.B 1 (.B 122 (.B 127 (.B 14645 (.I 136 (.B 138 (.I 151188255292215 (.B 52 (.B 2153395727 (.I 656745250 (.B 16686 (.L 31096) (.L 0))) (.B 16686 (.L 31096) (.L 0))) (.L 2155444278))) (.L 71666481046306))) (.L 312879854587901123044130)) (.L 20504894150419351894571164450)) (.L 38414153792430882)) (.I 8922915 (.B 122 (.B 138 (.L 9908334212606343991) (.L 16686)) (.L 31096))))) (.L 166267468016422815272482319)) (.L 10896504783924285931798354333711))) (.L 10082480300887300024414733935394)) (.L 9910304537443319599)) (.L 649481718196680326590213))) (.L 2555477045348517414147)) (.L 2555477057452003765765)) (.L 2537037961705462502149)) (.L 2537037961705462502405))) (.B 69 (.B 70 (.B 126 (.B 124 (.I 91 (.B 139 (.B 9207108 (.B 44 (.I 92 (.B 60 (.B 34164 (.I 16 (.B 120 (.B 34879 (.I 73 (.B 1 (.B 2 (.I 141211449374223 (.B 134 (.B 138 (.B 2306949175 (.I 2273605234 (.B 4625 (.L 19016) (.L 0))) (.B 4625 (.L 19016) (.L 0))) (.L 2222082632)) (.L 2169129015))) (.L 149002992620049)) (.L 149002992634440))) (.L 649353086914040559702287)) (.L 42564471809954662970396119311))) (.L 163830707741960744469088327)) (.L 10737123630588130098722021918791))) (.L 10896504783903669830353647964175)) (.L 6654713077999013903)) (.L 591999416906673402679311))) (.L 2573130601754935758863)) (.L 2314804127128964108303)) (.L 9114577879366373377)) (.L 2591577065475564586000))) (.B 6 (.B 22 (.B 24 (.B 80 (.B 7 (.B 6442760 (.B 93 (.I 42 (.B 131 (.I 116 (.B 74 (.B 23625 (.I 43 (.B 2 (.B 62 (.B 130 (.B 29040 (.I 133 (.B 134 (.I 149003009684338 (.B 108 (.B 656811300 (.I 2154715719 (.B 29993 (.L 15676) (.L 0))) (.B 29993 (.L 15676) (.L 0))) (.L 2154708284))) (.L 141241850939177))) (.L 564146790495831342851364)) (.L 36971924061955149360697582884)) (.L 36716473479472420)) (.I 8726310 (.B 62 (.B 134 (.L 9765061242672790844) (.L 29993)) (.L 15676))))) (.L 163835504617126233452789052)) (.L 10737123630587984837842813009212))) (.L 10336633041453066911773094192420))) (.L 2748703649430561305275105370785596)) (.L 2499927735721678089002)) (.L 163835264088296581751319048)) (.L 2499921781629972589064)) (.L 2481480426421379205127)) (.L 2481480426421379209224)) (.L 2499921782729484216840))) (.B 61 (.B 119 (.B 135 (.I 25 (.B 117 (.I 99 (.B 62 (.B 8815915 (.B 11 (.B 7452 (.I 8 (.B 33 (.B 7 (.B 67 (.B 17457 (.I 98 (.B 79 (.I 29798870419718 (.B 139 (.B 1177755405 (.I 1768449894 (.B 25624 (.L 20816) (.L 0))) (.B 25624 (.L 20816) (.L 0))) (.L 1734758736))) (.L 115897132274000))) (.L 383992483059345704945926)) (.L 25165331684819282559102683398)) (.L 19778303782100749)) (.I 6430477 (.B 7 (.L 5859212914079435014) (.L 25624))))) (.L 127430244566524056611329814)) (.L 8351268507911721139242022737686)) (.L 27673952144197638)) (.L 2460501493638202001414))) (.L 9693264145777432072))) (.L 9611634131118009096)) (.L 2461875955740723123720)) (.L 2499922084081907477256))) (.B 15 (.B 17 (.B 71 (.B 72 (.I 49 (.B 1 (.B 4788226 (.B 101 (.I 50 (.B 21 (.B 19973 (.I 68 (.B 3 (.B 81 (.B 139 (.B 6408 (.I 125 (.B 140 (.I 138913305009933 (.B 7 (.B 1447889924 (.I 454494470 (.B 17731 (.L 31867) (.L 0))) (.B 17731 (.L 31867) (.L 0))) (.L 2088457740))) (.L 76154519619846))) (.L 331843321390186688743686)) (.L 35321240266148102)) (.L 21747683910627277075546441734)) (.I 8198921 (.B 139 (.B 140 (.L 9114295360661167885) (.L 17731)) (.L 31867))))) (.L 152917245365734400857017348)) (.L 10021584592288770004790994011396))) (.L 6439227638640219007523431712774)) (.L 9114578089769448242)) (.L 597332989694437970096656))) (.L 2591571993406865543169)) (.L 2591571996709713293840)) (.L 2573139663952087683074)) (.L 2573139663952087683344))
private noncomputable def mainTree : ISTree := .B 10 (.B 97 (mainTree_9) (.B 65 (.B 66 (.B 137 (.B 121 (.I 78 (.B 122 (.B 9078831 (.B 48 (.I 96 (.B 14 (.B 22612 (.I 5 (.B 89 (.B 3 (.B 123 (.B 32050 (.I 94 (.B 19 (.I 94911484070916 (.B 140 (.B 2119643917 (.I 1802135654 (.B 5396 (.L 24396) (.L 0))) (.B 5396 (.L 24396) (.L 0))) (.L 1785093964))) (.L 118104762225940))) (.L 596629262258814120168452)) (.L 39146639402808152335160511492)) (.L 35570705861718797)) (.I 6182669 (.B 3 (.B 19 (.L 6869768773546216452) (.L 5396)) (.L 24396))))) (.L 129857559384051609376738379)) (.L 8510345011793206839492091923531))) (.L 10021583213338654114794506552580)) (.L 6944372836514071812)) (.L 644019601116419354199300))) (.L 2517575345651200561925)) (.L 2517503288057162633989)) (.L 9910304430537770243)) (.L 2555477358774244290309))) (.B 34 (.B 36 (.B 56 (.B 109 (.B 52 (.B 7367733 (.B 97 (.I 28 (.B 101 (.I 84 (.B 95 (.B 24670 (.I 29 (.B 19 (.B 33 (.B 100 (.B 25442 (.I 88 (.B 89 (.I 118104779155302 (.B 79 (.B 454694678 (.I 1448234315 (.B 21771 (.L 8206) (.L 0))) (.B 21771 (.L 8206) (.L 0))) (.L 1448222734))) (.L 94924453006091))) (.L 497774392821186962069003)) (.L 32622142608958164674465437195)) (.L 28256770683705110)) (.I 5774106 (.B 33 (.B 89 (.L 7740114806721880078) (.L 21771)) (.L 8206))))) (.L 129857559382072471182843918)) (.L 8510345011811653583557127512078))) (.L 8351268507911812619708965262859))) (.L 2178648323023802197047640765319950)) (.L 1981397033776821640206)) (.L 135906929437485424151698446)) (.L 2073847771219269327886)) (.L 2073626247247560973579)) (.L 2073626247247611370763)) (.L 2073919828813307255822))

private noncomputable def cubeTree_0 : ISTree := .B 2565525302614715773942307564029188 (.B 2646178058611985129415020231664932 (.B 49 (.B 48 (.B 24928 (.B 31764 (.B 57 (.B 56 (.I 40 (.B 30068 (.L 131) (.L 0))) (.B 117 (.L 131) (.L 0))) (.L 33592)) (.L 0)) (.L 20)) (.B 97 (.L 124) (.L 0))) (.L 31792)) (.B 57 (.B 56 (.I 40 (.B 30068 (.L 131) (.L 0))) (.B 117 (.L 131) (.L 0))) (.L 33592))) (.B 49 (.B 48 (.I 20 (.B 24928 (.L 124) (.L 0))) (.B 97 (.L 124) (.L 0))) (.L 31792))
private noncomputable def cubeTree_1 : ISTree := .B 2137924738025424030646598964286987 (.B 2789505224679359797102328543318031 (.B 25 (.B 24 (.B 21844 (.B 25866 (.B 45 (.B 44 (.I 17 (.B 23900 (.L 121) (.L 0))) (.B 93 (.L 121) (.L 0))) (.L 31020)) (.L 0)) (.L 10)) (.B 85 (.L 101) (.L 0))) (.L 25880)) (.B 45 (.B 44 (.I 17 (.B 23900 (.L 121) (.L 0))) (.B 93 (.L 121) (.L 0))) (.L 31020))) (.B 25 (.B 24 (.I 10 (.B 21844 (.L 101) (.L 0))) (.B 85 (.L 101) (.L 0))) (.L 25880))
private noncomputable def cubeTree_2 : ISTree := .B 168133739602880942264471404316745008388 (.L 174806289030828647544541719254161302820) (.L 0)
private noncomputable def cubeTree_3 : ISTree := .B 168133739602880942264471404316745008388 (.L 174806289030828647544541719254161302820) (.L 0)
private noncomputable def cubeTree_4 : ISTree := .B 168134289367100628744709996824801051908 (.L 158793204795831706805271396319437923620) (.L 0)
private noncomputable def cubeTree_5 : ISTree := .B 168134289367100628744709996824801051908 (.L 158793204795831706805271396319437923620) (.L 0)
private noncomputable def cubeTree_6 : ISTree := .B 182813014396231642525597640622605406223 (.L 140111035631544889203360633558478100246) (.L 0)
private noncomputable def cubeTree_7 : ISTree := .B 182813014396231642525597640622605406223 (.L 140111035631544889203360633558478100246) (.L 0)
private noncomputable def cubeTree_8 : ISTree := .B 140111035630923434960693536955678722826 (.L 182813014404931072723544512164245803023) (.L 0)
private noncomputable def cubeTree_9 : ISTree := .B 140111035630923434960693536955678722826 (.L 182813014404931072723544512164245803023) (.L 0)
private noncomputable def cubeTree_10 : ISTree := .B 2178648323023802197047640765319950 (.B 2748703649430561305275105370785596 (.B 28 (.B 10 (.B 24910 (.B 19488 (.B 42 (.B 40 (.I 72 (.B 23899 (.L 61) (.L 0))) (.B 61 (.L 93) (.L 0))) (.L 15656)) (.L 0)) (.L 76)) (.B 32 (.L 97) (.L 0))) (.L 8202)) (.B 42 (.B 40 (.I 72 (.B 23899 (.L 61) (.L 0))) (.B 61 (.L 93) (.L 0))) (.L 15656))) (.B 28 (.B 10 (.I 76 (.B 24910 (.L 32) (.L 0))) (.B 32 (.L 97) (.L 0))) (.L 8202))
private noncomputable def cubeTree_11 : ISTree := .B 1648442275492228396114893435635718 (.B 2581114957027148806250197690950434 (.B 50 (.B 48 (.B 25955 (.B 20549 (.B 63 (.B 44 (.I 109 (.B 33649 (.L 65) (.L 0))) (.B 65 (.L 131) (.L 0))) (.L 16684)) (.L 0)) (.L 80)) (.B 69 (.L 101) (.L 0))) (.L 17712)) (.B 63 (.B 44 (.I 109 (.B 33649 (.L 65) (.L 0))) (.B 65 (.L 131) (.L 0))) (.L 16684))) (.B 50 (.B 48 (.I 80 (.B 25955 (.L 69) (.L 0))) (.B 69 (.L 101) (.L 0))) (.L 17712))
private noncomputable def cubeTree_12 : ISTree := .B 134767714198448747415010827820406999046 (.L 174790589717516490728521951696579273506) (.L 0)
private noncomputable def cubeTree_13 : ISTree := .B 134767714198448747415010827820406999046 (.L 174790589717516490728521951696579273506) (.L 0)
private noncomputable def cubeTree_14 : ISTree := .B 180139042369081265702581944888559487047 (.L 142779896497998599554546772564392102987) (.L 0)
private noncomputable def cubeTree_15 : ISTree := .B 180139042369081265702581944888559487047 (.L 142779896497998599554546772564392102987) (.L 0)
private noncomputable def cubeTree_16 : ISTree := .B 93405612716167365054446664587586111494 (.L 88067850101526868575477240348436407074) (.L 0)
private noncomputable def cubeTree_17 : ISTree := .B 93405612716167365054446664587586111494 (.L 88067850101526868575477240348436407074) (.L 0)
private noncomputable def cubeTree_18 : ISTree := .B 142779896497686663488657501556645301770 (.L 180139042369081265702509304471535495720) (.L 0)
private noncomputable def cubeTree_19 : ISTree := .B 142779896497686663488657501556645301770 (.L 180139042369081265702509304471535495720) (.L 0)

structure Family where
  m1 : Nat
  c1 : List Cube
  initForb : Nat
  tree : ISTree

noncomputable def allFamilies : List Family := [
  { m1 := 255, c1 := [], initForb := 0, tree := mainTree },
  { m1 := 126, c1 := [(126, 76)], initForb := 18839764939294832153044389690470044446177385472400462479758287303070658101967462452953292840262405760162639761648933459257053526603678189541637632653889362816348298486470236978599593221220822438607760246097516098088039646066364916702751410691746076254640449292449722487822811167583975087803587819583675481979655901872576075133373936176191208420957272934023511665950178496279788931324042416956771077853507285720789577098632261286903657194656274727391285538195457, tree := cubeTree_0 },
  { m1 := 126, c1 := [(126, 50)], initForb := 18839764937101595377401099120617904090460712916936733511418370350095994789239780884456955397371012896482468953879629415675648219466763382480170152052445790125765857983292579582907964546785607699550146709493985488836540608016880898930580054834611135939639271632106406024937396108291158000606992561419378071191513816820124939615235080392483696589528407077948317977499440306169995294976686600413164168379120690676673771908675862384639516343813809842773076786284545, tree := cubeTree_1 },
  { m1 := 126, c1 := [(126, 108)], initForb := 18839764939294832153044389690470044446177385472400462676454564142088669800387947138792137303435966700595755227047742952549330401427305217921845233141239560969532233478077481790817670370153505238013293540292423266881859818494720959418856581521785986604899906149458162207718741313814821673784948415841774774634297586955578481167346894626885102203047605995022360793765642169967073451008800000890906396297068800647344216366226795904905526808198248924776855752411137, tree := cubeTree_2 },
  { m1 := 126, c1 := [(126, 76), (126, 108)], initForb := 18839764939294832153044389690470044446177385472400462676454564142088669800387947138792137303435966700595755227047742952549330401427305217921845233141239560969532233478077481790817670370153505238013293540292423266881859818494720959418856581521785986604899906149458162207718741313814821673784948415841774774634297586955578481167346894626885102203047605995022360793765642169967073451008800000890906396297068800647344216366226795904905526808198248924776855752411137, tree := cubeTree_3 },
  { m1 := 126, c1 := [(126, 72)], initForb := 18839764939294832153044389690499768347138979953806663248930710162275263437943539554555525660653564668988240253179902660607037642259338219696620768134233384715543332649266025400903026490911607454539725116086460469972076539139183442133315064447917891857195457273482630846789776937605201012482218562286266076760172073081797921982619672377268219030868683791195459742646059595070466727716229897215222069494326881451297903747634688060889516124383042762908034026964993, tree := cubeTree_4 },
  { m1 := 126, c1 := [(126, 76), (126, 72)], initForb := 18839764939294832153044389690499768347138979953806663248930710162275263437943539554555525660653564668988240253179902660607037642259338219696620768134233384715543332649266025400903026490911607454539725116086460469972076539139183442133315064447917891857195457273482630846789776937605201012482218562286266076760172073081797921982619672377268219030868683791195459742646059595070466727716229897215222069494326881451297903747634688060889516124383042762908034026964993, tree := cubeTree_5 },
  { m1 := 126, c1 := [(126, 54)], initForb := 18839764937101595377401099120617904090460712916936733511418370372994455159613927232604047674911924778729931124977916720915977935095339456284283575045382327178610804976931184152365432071434081195690891231009658384603916920375672693841519521253419660383276544634936332184749824204215724508744703275670228469339377882073229300293505404570754464455067582072845006051659239641067633237867675488095924614506184899202462835539571205572297983757334652709025927409960961, tree := cubeTree_6 },
  { m1 := 126, c1 := [(126, 50), (126, 54)], initForb := 18839764937101595377401099120617904090460712916936733511418370372994455159613927232604047674911924778729931124977916720915977935095339456284283575045382327178610804976931184152365432071434081195690891231009658384603916920375672693841519521253419660383276544634936332184749824204215724508744703275670228469339377882073229300293505404570754464455067582072845006051659239641067633237867675488095924614506184899202462835539571205572297983757334652709025927409960961, tree := cubeTree_7 },
  { m1 := 126, c1 := [(126, 18)], initForb := 18839764937101595377401099120617904090460712916936733511418370350095994789239780884456955397371012896482468953879629415675648219480353000087700384499561479020790233974138152736991339963683997537334489658096135280613779364494556258024498907727186016574606684496877689838070879642350258649656893850449261830618328359141557322124840563881558799558330422127151373324387498831849782649924428702981466827211361694779225326196058920812371291158045663896498193882417153, tree := cubeTree_8 },
  { m1 := 126, c1 := [(126, 50), (126, 18)], initForb := 18839764937101595377401099120617904090460712916936733511418370350095994789239780884456955397371012896482468953879629415675648219480353000087700384499561479020790233974138152736991339963683997537334489658096135280613779364494556258024498907727186016574606684496877689838070879642350258649656893850449261830618328359141557322124840563881558799558330422127151373324387498831849782649924428702981466827211361694779225326196058920812371291158045663896498193882417153, tree := cubeTree_9 },
  { m1 := 219, c1 := [(219, 138)], initForb := 18839764939294831630391071092104634400601643685308035570650891015004971740785773158401716556949495768636827601168591979359976895661180765306532733241406338217054541802017629668731188662708813356060405714985655358881866374067875148184792831702527607996412431797241240878381940829364197724148799125056201576056675235084553009930361159816680757837137573270833678024802145947186664945935184945072818889499097997091091213390576149965367233395021425717102151588644865, tree := cubeTree_10 },
  { m1 := 219, c1 := [(219, 81)], initForb := 18839764939294832153044389690470058952717628584091210827420030919478071552574612678981634175402558666876973626104915776509646409217877577836515110258849893204990228357102069865617824540649113095870122823339580549170680617111425827311608923266340958326506963477207765729200859671646554849153061389475105575411665751960406320261155588441627144890702520601597857434370208746506342520797402616483990167867948314115283769238280439473153375995780382878273743729199105, tree := cubeTree_11 },
  { m1 := 219, c1 := [(219, 209)], initForb := 18839764939294832153044389690470058952717628584091210827420030919478071552574612678981634175402558666876973626104915776509646409217877577836515110258849893204990228357102069865617824540649113095870122823339580549170680617111425827311610403863324343369442725609303082682740118773682513717933026759726021893874773788569252784781620136406774039201846957716164164548124778691802588442035737867578546891108321328589524210232040080994298554588988229676731298077476865, tree := cubeTree_12 },
  { m1 := 219, c1 := [(219, 81), (219, 209)], initForb := 18839764939294832153044389690470058952717628584091210827420030919478071552574612678981634175402558666876973626104915776509646409217877577836515110258849893204990228357102069865617824540649113095870122823339580549170680617111425827311610403863324343369442725609303082682740118773682513717933026759726021893874773788569252784781620136406774039201846957716164164548124778691802588442035737867578546891108321328589524210232040080994298554588988229676731298077476865, tree := cubeTree_13 },
  { m1 := 219, c1 := [(219, 139)], initForb := 18839764939294831630391071092104634400601643685308035570650891015004971740785773158401716556949495768636827601168591979359976895661180765306532733241406338217054541802017629668731188662708813356060405714985655358881866374067875148184792831702527607996412431797246027280084600862901731553586280032281651163364887612325004473856393785783997076963994308582544129377713589210032740737598521813288573771557812913902519226523806966622717578463965269684189044758546433, tree := cubeTree_14 },
  { m1 := 219, c1 := [(219, 138), (219, 139)], initForb := 18839764939294831630391071092104634400601643685308035570650891015004971740785773158401716556949495768636827601168591979359976895661180765306532733241406338217054541802017629668731188662708813356060405714985655358881866374067875148184792831702527607996412431797246027280084600862901731553586280032281651163364887612325004473856393785783997076963994308582544129377713589210032740737598521813288573771557812913902519226523806966622717578463965269684189044758546433, tree := cubeTree_15 },
  { m1 := 219, c1 := [(219, 80)], initForb := 18839764939294832153044389690499768347138979954631667426357987603832006968963776849391968923164404882567259531262436774111284158114665038202009676505252757412449151651248658327470695284163607227566941226281487601818054486432082845991779248453536537224899429568975391626361345723030086579300506073515479100055816474225925933311131638992950323874411934739033487271272578384619922004965608377199974544533080856204346099034241787245740678715416234511795033739364353, tree := cubeTree_16 },
  { m1 := 219, c1 := [(219, 81), (219, 80)], initForb := 18839764939294832153044389690499768347138979954631667426357987603832006968963776849391968923164404882567259531262436774111284158114665038202009676505252757412449151651248658327470695284163607227566941226281487601818054486432082845991779248453536537224899429568975391626361345723030086579300506073515479100055816474225925933311131638992950323874411934739033487271272578384619922004965608377199974544533080856204346099034241787245740678715416234511795033739364353, tree := cubeTree_17 },
  { m1 := 219, c1 := [(219, 10)], initForb := 18839764939294831630391071092104634400601643685308035570650891015004971740785773158401716556949495768636827601168591979359976895661180765306533505344912669774382097757211386229873943374180561894619490225940422162222473009446685312726061956407504108535750879857196177052137301205665558255369254848727579311297056320936432291429175205266548549662258442426675210974770937974431428373563933422549599646237777883855915920868428808385319091081467097732485525197031425, tree := cubeTree_18 },
  { m1 := 219, c1 := [(219, 138), (219, 10)], initForb := 18839764939294831630391071092104634400601643685308035570650891015004971740785773158401716556949495768636827601168591979359976895661180765306533505344912669774382097757211386229873943374180561894619490225940422162222473009446685312726061956407504108535750879857196177052137301205665558255369254848727579311297056320936432291429175205266548549662258442426675210974770937974431428373563933422549599646237777883855915920868428808385319091081467097732485525197031425, tree := cubeTree_19 }
]

noncomputable def cubes6 : List Cube :=
  [(126, 76), (126, 50), (126, 108), (126, 72), (126, 54), (126, 18),
   (219, 138), (219, 81), (219, 209), (219, 139), (219, 80), (219, 10)]

noncomputable def cubeEq (a b : Cube) : Bool := Bool.and (Nat.beq a.1 b.1) (Nat.beq a.2 b.2)

theorem cubeEq_iff (a b : Cube) : cubeEq a b = true ↔ a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [cubeEq, Bool.and_eq_true, nat_beq_iff, Prod.mk.injEq]

noncomputable def checkAllCubes6 : Bool :=
  cubes6.all fun c =>
    Bool.and (Nat.ble (Nat.succ c.1) 256) <|
    Bool.and (Nat.ble (Nat.succ c.2) 256) <|
    Bool.and (Bool.not (fastMatchesCube c 0)) <|
    Bool.and (rangeAll 8 0 140 (fun i => Bool.not (fastMatchesCube c (valid8Pat i)))) <|
             (cubes6.all fun c' => boolEq (fastMatchesCube c' c.2) (cubeEq c' c))

theorem checkAllCubes6_ok : checkAllCubes6 = true := by decide +kernel

noncomputable def checkInitForbEntry (c1 : List Cube) (m1 f0 i : Nat) : Bool :=
  let d := digitB f0 i
  Bool.and (Nat.ble d 1) <|
    Bool.or (Nat.beq d 1)
      (c1.all fun cB => Bool.and (Bool.not (fastMatchesCube cB (valid8Pat i))) (cubesBlock (255, valid8Pat i) cB m1))

noncomputable def checkFamily (fam : Family) : Bool :=
  Bool.and (Nat.ble (Nat.succ fam.m1) 256) <|
  Bool.and (Nat.ble (Nat.succ fam.initForb) boundB_140) <|
  Bool.and (allDirs.all fun k => boolEq (rawBit fam.m1 (negDir k).val) (rawBit fam.m1 k.val)) <|
  Bool.and (fam.c1.all fun c => Bool.and (cubes6.any (cubeEq · c)) (Nat.beq c.1 fam.m1)) <|
  Bool.and (fam.c1.all fun cA => fam.c1.all fun cB => cubesBlock cA cB 255) <|
  Bool.and (rangeAll 8 0 140 (checkInitForbEntry fam.c1 fam.m1 fam.initForb)) <|
           (checkTreeB 250 fam.initForb fam.tree)

noncomputable def famsDistinctC1 (f1 f2 : Family) : Bool :=
  cubes6.any fun c => Bool.xor (f1.c1.any (cubeEq · c)) (f2.c1.any (cubeEq · c))

noncomputable def checkPairwiseFams : List Family → Bool
  | [] => true
  | f :: fs => Bool.and (fs.all (famsDistinctC1 f)) (checkPairwiseFams fs)

theorem checkPairwiseFams_ok : checkPairwiseFams allFamilies = true := by decide +kernel

theorem checkAllFamilies_ok : allFamilies.all checkFamily = true := by decide +kernel

/-! ## 7. Final Assembly: Reversibility, Distinctness, and Cardinality -/

theorem and_255_eq_self (p : Nat) (hp : p < 256) : (p &&& 255) = p := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 8
  · rw [testBit_255 ⟨i, hi⟩, Bool.and_true]
  · have h2 : 256 ≤ 2 ^ i := by
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hp h2), Bool.false_and]

theorem and_255_and_lt (p m : Nat) (hm : m < 256) : ((p &&& 255) &&& m) = (p &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < 8
  · rw [testBit_255 ⟨i, hi⟩, Bool.and_true]
  · have h2 : 256 ≤ 2 ^ i := by
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm h2), Bool.and_false, Bool.and_false]

theorem cubes6_lt (c : Cube) (hc : c ∈ cubes6) : c.1 < 256 ∧ c.2 < 256 := by
  have h := List.all_eq_true.mp checkAllCubes6_ok c hc
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨by omega, by omega⟩

theorem cubes6_props (c : Cube) (hc : c ∈ cubes6) :
    c.1 < 256 ∧ c.2 < 256 ∧ matchesCube c 0 = false ∧
    (∀ i < 140, matchesCube c (valid8Pat i) = false) ∧
    (∀ c' ∈ cubes6, matchesCube c' c.2 = cubeEq c' c) := by
  have h := List.all_eq_true.mp checkAllCubes6_ok c hc
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h
  rcases h with ⟨h1, h2, h0, hv8, hrep⟩
  have hlt1 : c.1 < 256 := by omega
  have hlt2 : c.2 < 256 := by omega
  rw [fastMatchesCube_eq c 0 hlt1 hlt2] at h0
  refine ⟨hlt1, hlt2, h0, ?_, ?_⟩
  · intro i hi
    have hri := rangeAll_spec (fun j => Bool.not (fastMatchesCube c (valid8Pat j))) 8 0 140 hv8 i (Nat.zero_le i) hi
    simp only [Bool.not_eq_true'] at hri
    rwa [fastMatchesCube_eq c (valid8Pat i) hlt1 hlt2] at hri
  · intro c' hc'
    have hlt' := cubes6_lt c' hc'
    have hr := (boolEq_iff _ _).mp (List.all_eq_true.mp hrep c' hc')
    rwa [fastMatchesCube_eq c' c.2 hlt'.1 hlt'.2] at hr

theorem family_props (fam : Family) (hf : fam ∈ allFamilies) :
    fam.m1 < 256 ∧
    (∀ k, digitB fam.initForb k ≤ 2040 - 8 * 250) ∧
    (∀ k : Fin 8, fam.m1.testBit (negDir k).val = fam.m1.testBit k.val) ∧
    (∀ c ∈ fam.c1, c ∈ cubes6 ∧ c.1 = fam.m1) ∧
    (∀ cA ∈ fam.c1, ∀ cB ∈ fam.c1, cubesBlock cA cB 255 = true) ∧
    (∀ i < 140, digitB fam.initForb i = 0 →
      ∀ cB ∈ fam.c1, cubesBlock (255, valid8Pat i) cB fam.m1 = true) ∧
    checkTreeB 250 fam.initForb fam.tree = true := by
  have h := List.all_eq_true.mp checkAllFamilies_ok fam hf
  simp only [checkFamily, boundB_140, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨hm1, hfb, hsym, hc1, hb1, hcm, htr⟩
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, htr⟩
  · intro k
    by_cases hk : k < 140
    · have hci := rangeAll_spec (checkInitForbEntry fam.c1 fam.m1 fam.initForb) 8 0 140 hcm k (Nat.zero_le k) hk
      simp only [checkInitForbEntry, Bool.and_eq_true, Nat.ble_eq] at hci
      have := hci.1; omega
    · have hfb' : fam.initForb < 2048 ^ 140 := by
        rw [nat_pow_eq] at hfb; omega
      rw [digitB_eq_zero_of_lt fam.initForb 140 k hfb' (by omega)]
      omega
  · intro k
    have hk := (boolEq_iff _ _).mp (List.all_eq_true.mp hsym k (mem_allDirs k))
    rwa [rawBit_eq_testBit, rawBit_eq_testBit] at hk
  · intro c hc
    have hcc := List.all_eq_true.mp hc1 c hc
    simp only [Bool.and_eq_true, List.any_eq_true, cubeEq_iff, nat_beq_iff] at hcc
    rcases hcc with ⟨⟨c', hc', rfl⟩, hcm1⟩
    exact ⟨hc', hcm1⟩
  · intro cA hcA cB hcB
    exact List.all_eq_true.mp (List.all_eq_true.mp hb1 cA hcA) cB hcB
  · intro i hi hdz cB hcB
    have hci := rangeAll_spec (checkInitForbEntry fam.c1 fam.m1 fam.initForb) 8 0 140 hcm i (Nat.zero_le i) hi
    simp only [checkInitForbEntry, hdz, Bool.and_eq_true, Bool.or_eq_true, nat_beq_iff] at hci
    rcases hci.2 with h1 | hall
    · omega
    · have hcb := List.all_eq_true.mp hall cB hcB
      simp only [Bool.and_eq_true] at hcb
      exact hcb.2

noncomputable def famPred (c1 : List Cube) (S : List Nat) (p : Nat) : Bool :=
  inCubes c1 p || inCubes (S.map (fun i => (255, valid8Pat i))) p

noncomputable def famRules (neg : Bool) (fam : Family) : List LocalRule :=
  fam.tree.toList.map (fun S => mkRule neg (famPred fam.c1 S))

noncomputable def allRules : List LocalRule :=
  [false, true].flatMap (fun neg => allFamilies.flatMap (famRules neg))

noncomputable def totalCount : Nat :=
  2 * (allFamilies.map (fun fam => fam.tree.count)).sum

theorem totalCount_gt : 33070982 < totalCount := by decide +kernel

theorem allRules_length : allRules.length = totalCount := by
  have hfam : ∀ neg, (allFamilies.flatMap (famRules neg)).length =
      (allFamilies.map (fun fam => fam.tree.count)).sum := by
    intro neg
    rw [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun fam _ => by
      rw [famRules, List.length_map, ISTree_toList_length])
  simp only [allRules, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, hfam, totalCount]
  omega

theorem famPred_zero (fam : Family) (hf : fam ∈ allFamilies) (S : List Nat)
    (hS : ∀ i ∈ S, i < 140) : famPred fam.c1 S 0 = false := by
  have hc1 := (family_props fam hf).2.2.2.1
  have h1 : inCubes fam.c1 0 = false := by
    cases h : inCubes fam.c1 0
    · rfl
    · rw [inCubes_eq_true] at h
      rcases h with ⟨c, hc, hm⟩
      have h0 := (cubes6_props c (hc1 c hc).1).2.2.1
      rw [hm] at h0; exact Bool.noConfusion h0
  have h2 : inCubes (S.map (fun i => (255, valid8Pat i))) 0 = false := by
    cases h : inCubes (S.map (fun i => (255, valid8Pat i))) 0
    · rfl
    · rw [inCubes_eq_true] at h
      rcases h with ⟨cu, hcu, hm⟩
      rw [List.mem_map] at hcu
      rcases hcu with ⟨i, hi, rfl⟩
      simp only [matchesCube, beq_iff_eq] at hm
      have hz : (0 &&& 255) = 0 := rfl
      rw [hz] at hm
      exact False.elim (valid8Pat_ne_zero i (hS i hi) hm.symm)
  simp only [famPred, h1, h2, Bool.false_or]

theorem allRules_reversible : ∀ f ∈ allRules, IsReversible f := by
  intro f hf
  simp only [allRules, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ⟨neg, hneg, fam, hfam, hmem⟩
  rw [famRules, List.mem_map] at hmem
  rcases hmem with ⟨S, hS, rfl⟩
  rcases family_props fam hfam with ⟨hm1_lt, hforb_bd, hm1_sym, hc1_sub, hB1_b, hOW_b, htree_ok⟩
  rcases checkTreeB_sound 250 fam.initForb fam.tree (by decide) hforb_bd htree_ok with ⟨hVS, _⟩
  rcases hVS S hS with ⟨hS_mem, hS_ind⟩
  have hrev_false : IsReversible (mkRule false (famPred fam.c1 S)) := by
    apply oneWay_triangular_reversible fam.c1 (S.map (fun i => (255, valid8Pat i))) fam.m1
      hm1_lt hm1_sym (fun c hc => (hc1_sub c hc).2)
    · intro cu hcu
      rw [List.mem_map] at hcu
      rcases hcu with ⟨i, _, rfl⟩
      show 255 < 256
      decide
    · intro c1 hc1 c2 hc2 p hm1
      rw [List.mem_map] at hc2
      rcases hc2 with ⟨i, hi, rfl⟩
      cases hm2 : matchesCube (255, valid8Pat i) p
      · rfl
      · simp only [matchesCube, beq_iff_eq] at hm1 hm2
        have hlt := (cubes6_props c1 (hc1_sub c1 hc1).1).1
        have hmatch : matchesCube c1 (valid8Pat i) = true := by
          simp only [matchesCube, beq_iff_eq]
          rw [← hm2, and_255_and_lt p c1.1 hlt, hm1]
        have hfalse := (cubes6_props c1 (hc1_sub c1 hc1).1).2.2.2.1 i (hS_mem i hi).1
        rw [hmatch] at hfalse
        exact Bool.noConfusion hfalse
    · intro cA hcA cB hcB u hu
      exact cubesBlock_sound cA cB 255 (hB1_b cA hcA cB hcB) u hu
    · intro cA hcA cB hcB u _
      rw [List.mem_map] at hcA hcB
      rcases hcA with ⟨i, hi, rfl⟩
      rcases hcB with ⟨j, hj, rfl⟩
      exact hS_ind i hi j hj u
    · intro cA hcA cB hcB u hu
      rw [List.mem_map] at hcA
      rcases hcA with ⟨i, hi, rfl⟩
      exact cubesBlock_sound (255, valid8Pat i) cB fam.m1
        (hOW_b i (hS_mem i hi).1 (hS_mem i hi).2 cB hcB) u hu
  rcases hneg with rfl | rfl
  · exact hrev_false
  · exact isReversible_neg _ hrev_false

theorem pairwise_of_checkPairwiseFams (l : List Family) (h : checkPairwiseFams l = true) :
    l.Pairwise (fun f1 f2 => famsDistinctC1 f1 f2 = true) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons f fs ih =>
    simp only [checkPairwiseFams, Bool.and_eq_true] at h
    rw [List.pairwise_cons]
    exact ⟨fun f2 hf2 => List.all_eq_true.mp h.1 f2 hf2, ih h.2⟩

theorem allRules_pairwise : allRules.Pairwise (· ≠ ·) := by
  have hPairFam := pairwise_of_checkPairwiseFams allFamilies checkPairwiseFams_ok
  have hNegRules : ∀ neg, (allFamilies.flatMap (famRules neg)).Pairwise (· ≠ ·) := by
    intro neg
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro fam hfam
      rw [famRules, List.pairwise_map]
      rcases family_props fam hfam with ⟨_, hforb_bd, _, hc1_sub, _, _, htree_ok⟩
      rcases checkTreeB_sound 250 fam.initForb fam.tree (by decide) hforb_bd htree_ok with ⟨hVS, hDiff⟩
      refine List.Pairwise.imp_of_mem ?_ hDiff
      intro S1 S2 hS1 hS2 ⟨v, hv⟩ heq
      have h01 := famPred_zero fam hfam S1 (fun i hi => (hVS S1 hS1).1 i hi |>.1)
      have h02 := famPred_zero fam hfam S2 (fun i hi => (hVS S2 hS2).1 i hi |>.1)
      have hpred := (mkRule_injective h01 h02 heq).2
      have hv_lt : v < 140 := by
        by_cases h1 : v ∈ S1
        · exact ((hVS S1 hS1).1 v h1).1
        · by_cases h2 : v ∈ S2
          · exact ((hVS S2 hS2).1 v h2).1
          · exact False.elim (hv (propext ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩))
      have hpv := hpred (valid8Pat v) (valid8Pat_lt v hv_lt)
      have hc1f : inCubes fam.c1 (valid8Pat v) = false := by
        cases h : inCubes fam.c1 (valid8Pat v)
        · rfl
        · rw [inCubes_eq_true] at h
          rcases h with ⟨c, hc, hm⟩
          have hf := (cubes6_props c (hc1_sub c hc).1).2.2.2.1 v hv_lt
          rw [hm] at hf; exact Bool.noConfusion hf
      have hiff : ∀ (S : List Nat), (∀ i ∈ S, i < 140) →
          (inCubes (S.map (fun i => (255, valid8Pat i))) (valid8Pat v) = true ↔ v ∈ S) := by
        intro S hS
        rw [inCubes_eq_true]
        constructor
        · rintro ⟨cu, hcu, hm⟩
          rw [List.mem_map] at hcu
          rcases hcu with ⟨i, hi, rfl⟩
          simp only [matchesCube, beq_iff_eq] at hm
          rw [and_255_eq_self (valid8Pat v) (valid8Pat_lt v hv_lt)] at hm
          have hvi := valid8Pat_inj v i hv_lt (hS i hi) hm
          exact hvi ▸ hi
        · intro hvin
          refine ⟨(255, valid8Pat v), List.mem_map.mpr ⟨v, hvin, rfl⟩, ?_⟩
          simp only [matchesCube, beq_iff_eq]
          exact and_255_eq_self (valid8Pat v) (valid8Pat_lt v hv_lt)
      simp only [famPred, hc1f, Bool.false_or] at hpv
      have h1 := hiff S1 (fun i hi => ((hVS S1 hS1).1 i hi).1)
      have h2 := hiff S2 (fun i hi => ((hVS S2 hS2).1 i hi).1)
      exact hv (propext (h1.symm.trans (by rw [hpv]; exact h2)))
    · refine List.Pairwise.imp_of_mem ?_ hPairFam
      intro f1 f2 hf1 hf2 hdist x hx y hy heq
      rw [famRules, List.mem_map] at hx hy
      rcases hx with ⟨S1, hS1, rfl⟩
      rcases hy with ⟨S2, hS2, rfl⟩
      have hp1 := family_props f1 hf1
      have hp2 := family_props f2 hf2
      have hV1 := (checkTreeB_sound 250 f1.initForb f1.tree (by decide) hp1.2.1 hp1.2.2.2.2.2.2).1 S1 hS1
      have hV2 := (checkTreeB_sound 250 f2.initForb f2.tree (by decide) hp2.2.1 hp2.2.2.2.2.2.2).1 S2 hS2
      have h01 := famPred_zero f1 hf1 S1 (fun i hi => (hV1.1 i hi).1)
      have h02 := famPred_zero f2 hf2 S2 (fun i hi => (hV2.1 i hi).1)
      have hpred := (mkRule_injective h01 h02 heq).2
      rw [famsDistinctC1, List.any_eq_true] at hdist
      rcases hdist with ⟨c, hc6, hne⟩
      have hcprops := cubes6_props c hc6
      have hpc := hpred c.2 hcprops.2.1
      have hnotS : ∀ (S : List Nat), (∀ i ∈ S, i < 140) →
          inCubes (S.map (fun i => (255, valid8Pat i))) c.2 = false := by
        intro S hS
        cases h : inCubes (S.map (fun i => (255, valid8Pat i))) c.2
        · rfl
        · rw [inCubes_eq_true] at h
          rcases h with ⟨cu, hcu, hm⟩
          rw [List.mem_map] at hcu
          rcases hcu with ⟨i, hi, rfl⟩
          simp only [matchesCube, beq_iff_eq] at hm
          rw [and_255_eq_self c.2 hcprops.2.1] at hm
          have hself := hcprops.2.2.2.2 c hc6
          have hceq : cubeEq c c = true := (cubeEq_iff c c).mpr rfl
          rw [hceq, hm] at hself
          have hf := hcprops.2.2.2.1 i (hS i hi)
          rw [hself] at hf; exact Bool.noConfusion hf
      have hmatchC1 : ∀ (l : List Cube), (∀ c' ∈ l, c' ∈ cubes6) →
          inCubes l c.2 = l.any (cubeEq · c) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hsub
          have ih' := ih (fun c' hc' => hsub c' (List.mem_cons_of_mem x hc'))
          simp only [inCubes, List.any_cons] at ih' ⊢
          rw [hcprops.2.2.2.2 x (hsub x List.mem_cons_self), ih']
      simp only [famPred, hnotS S1 (fun i hi => (hV1.1 i hi).1),
        hnotS S2 (fun i hi => (hV2.1 i hi).1), Bool.or_false] at hpc
      rw [hmatchC1 f1.c1 (fun c' hc' => (hp1.2.2.2.1 c' hc').1),
          hmatchC1 f2.c1 (fun c' hc' => (hp2.2.2.2.1 c' hc').1)] at hpc
      rw [hpc, Bool.xor_self] at hne
      exact Bool.noConfusion hne
  simp only [allRules, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [List.pairwise_append]
  refine ⟨hNegRules false, hNegRules true, ?_⟩
  intro x hx y hy heq
  rw [List.mem_flatMap] at hx hy
  rcases hx with ⟨f1, hf1, hx⟩
  rcases hy with ⟨f2, hf2, hy⟩
  rw [famRules, List.mem_map] at hx hy
  rcases hx with ⟨S1, hS1, rfl⟩
  rcases hy with ⟨S2, hS2, rfl⟩
  have hp1 := family_props f1 hf1
  have hp2 := family_props f2 hf2
  have hV1 := (checkTreeB_sound 250 f1.initForb f1.tree (by decide) hp1.2.1 hp1.2.2.2.2.2.2).1 S1 hS1
  have hV2 := (checkTreeB_sound 250 f2.initForb f2.tree (by decide) hp2.2.1 hp2.2.2.2.2.2.2).1 S2 hS2
  have h01 := famPred_zero f1 hf1 S1 (fun i hi => (hV1.1 i hi).1)
  have h02 := famPred_zero f2 hf2 S2 (fun i hi => (hV2.1 i hi).1)
  have hneg := (mkRule_injective h01 h02 heq).1
  exact Bool.noConfusion hneg

end ReversibleCAProof

theorem tighter_lower_bound_R :
    ∃ (N : Nat) (L : List LocalRule), 33070982 < N ∧ N ≤ L.length ∧ L.Pairwise (· ≠ ·) ∧ ∀ f ∈ L, IsReversible f :=
  ⟨ReversibleCAProof.totalCount,
   ReversibleCAProof.allRules,
   ReversibleCAProof.totalCount_gt,
   Nat.le_of_eq ReversibleCAProof.allRules_length.symm,
   ReversibleCAProof.allRules_pairwise,
   ReversibleCAProof.allRules_reversible⟩

end ReversibleCA
