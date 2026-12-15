module

public import JSP1049.CanonicalBridge
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Computable canonical-section certificates (`JSP-001049`)

Part A (this file, first half): polynomial helpers, radical/linear ideal
membership checkers (`checkIdealMem`, `checkLinIdealMem`), Kähler differential
relation checker (`checkDiffRel`), and their soundness/completeness theorems.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith

namespace JSP1049

/-! ## 1. Polynomial degree, homogenization, and chart generators -/

/-- Maximum monomial length occurring in a `Poly`. -/
def polyMaxDeg : Poly → ℕ
  | [] => 0
  | (m, _) :: ts => max m.length (polyMaxDeg ts)

/-- Homogenize `p` on standard chart `i` to degree `D` (for `D ≥ polyMaxDeg p`). -/
def polyHomogAt (i D : ℕ) (p : Poly) : Poly :=
  p.map fun (m, c) => (sortMon (m ++ List.replicate (D - m.length) i), c)

/-- Single variable polynomial `X_k`. -/
def polyVar (k : ℕ) : Poly := [([k], [(1, 1)])]

/-- `k`-th power of variable `X_i`. -/
def polyVarPow (i k : ℕ) : Poly := [(List.replicate k i, [(1, 1)])]

/-- Affine chart generators for chart `i`: `(X_i - 1)` together with dehomogenized `Fs`. -/
def chartGens (q : Coeff) (n i : ℕ) (Fs : List Poly) : List Poly :=
  polySub q n (polyVar i) polyOne :: Fs.map (polyDehomogenize i)

/-- Sum of `p_j * g_j` over two aligned lists. -/
def polyDot (q : Coeff) (n : ℕ) (ps gs : List Poly) : Poly :=
  (List.zip ps gs).foldl (fun acc pg => polyAdd q n acc (polyMul q n pg.1 pg.2)) []

/-- Power of a polynomial `p ^ m` computed modulo `q` with `n` variables. -/
def polyPow (q : Coeff) (n : ℕ) (p : Poly) : ℕ → Poly
  | 0 => polyOne
  | m + 1 => polyMul q n p (polyPow q n p m)

/-- Embed a univariate polynomial `g : Coeff` into the `k`-th variable as a `Poly`. -/
def univarToPoly (k : ℕ) (g : Coeff) : Poly :=
  (List.zipIdx g).map fun (c, j) => (List.replicate j k, [c])

/-- Gluing difference for a degree-`d` homogeneous section represented by `p_i` on chart `i`
and `p_j` on chart `j`, cleared to degree `2 * D - d` where `D = max d (max (deg p_i) (deg p_j))`. -/
def gluingDiff (q : Coeff) (n d i j : ℕ) (pi pj : Poly) : Poly :=
  let D := max d (max (polyMaxDeg pi) (polyMaxDeg pj))
  let lhs := polyMul q n (polyVarPow j (D - d)) (polyHomogAt i D pi)
  let rhs := polyMul q n (polyVarPow i (D - d)) (polyHomogAt j D pj)
  polySub q n lhs rhs

private noncomputable def monVal' {K : Type} [Field K] (n : ℕ) (m : List ℕ) : MvPolynomial (Fin n) K :=
  (m.map fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0).prod

private theorem polyVal_nil' {K : Type} [Field K] (α : K) (n : ℕ) :
    Poly.val ([] : Poly) α n = 0 := rfl

private theorem polyVal_cons' {K : Type} [Field K] (z : List ℕ × Coeff) (p : Poly) (α : K) (n : ℕ) :
    Poly.val (z :: p) α n = MvPolynomial.C (Coeff.eval z.2 α) * monVal' n z.1 + Poly.val p α n := rfl

private theorem monVal'_nil {K : Type} [Field K] (n : ℕ) :
    monVal' (K := K) n [] = 1 := rfl

private theorem monVal'_cons {K : Type} [Field K] (n i : ℕ) (m : List ℕ) :
    monVal' (K := K) n (i :: m) =
      (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0) * monVal' n m := by
  simp [monVal']

private theorem monVal'_replicate {K : Type} [Field K] {n i : ℕ} (hi : i < n) :
    ∀ k : ℕ, monVal' (K := K) n (List.replicate k i) = (MvPolynomial.X (⟨i, hi⟩ : Fin n)) ^ k
  | 0 => monVal'_nil n
  | k + 1 => by
    rw [List.replicate_succ, monVal'_cons, dite_eq_left hi, monVal'_replicate hi k, pow_succ']

theorem polyVar_val {K : Type} [Field K] (α : K) {n k : ℕ} (hk : k < n) :
    (polyVar k).val α n = MvPolynomial.X (⟨k, hk⟩ : Fin n) := by
  unfold polyVar
  rw [polyVal_cons', polyVal_nil', add_zero]
  have hc : Coeff.eval ([(1, 1)] : Coeff) α = 1 := by simp [Coeff.eval]
  rw [hc, map_one, one_mul]
  simp [monVal', hk]

theorem polyVarPow_val {K : Type} [Field K] (α : K) {n i : ℕ} (hi : i < n) (k : ℕ) :
    (polyVarPow i k).val α n = (MvPolynomial.X (⟨i, hi⟩ : Fin n)) ^ k := by
  unfold polyVarPow
  rw [polyVal_cons', polyVal_nil', add_zero]
  have hc : Coeff.eval ([(1, 1)] : Coeff) α = 1 := by simp [Coeff.eval]
  rw [hc, map_one, one_mul, monVal'_replicate hi k]

theorem polyDot_val {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) :
    ∀ (ps gs : List Poly),
      (polyDot q n ps gs).val α n =
        ((List.zip ps gs).map (fun pg => pg.1.val α n * pg.2.val α n)).sum
  | [], _ => by simp [polyDot, Poly.val, decodePoly]
  | _, [] => by simp [polyDot, Poly.val, decodePoly]
  | p :: ps, g :: gs => by
    unfold polyDot
    simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.sum_cons]
    have hfold : ∀ (xs : List (Poly × Poly)) (acc : Poly),
        (xs.foldl (fun a pg => polyAdd q n a (polyMul q n pg.1 pg.2)) acc).val α n =
        acc.val α n + (xs.map (fun pg => pg.1.val α n * pg.2.val α n)).sum := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih,
          polyAdd_val hq, polyMul_val hq]
        ring
    rw [hfold, polyAdd_val hq, polyMul_val hq]
    simp [Poly.val, decodePoly]

theorem polyPow_val {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p : Poly) :
    ∀ m : ℕ, (polyPow q n p m).val α n = (p.val α n) ^ m
  | 0 => by simp [polyPow, polyOne_val]
  | m + 1 => by simp [polyPow, polyMul_val hq, polyPow_val hq n p m, pow_succ']

theorem univarToPoly_val {K : Type} [Field K] [CharZero K] (α : K) {n k : ℕ} (hk : k < n) (g : Coeff) :
    (univarToPoly k g).val α n =
      Polynomial.aeval (MvPolynomial.X (⟨k, hk⟩ : Fin n))
        ((Coeff.val g).map (algebraMap ℚ K)) := by
  have haux : ∀ (gs : Coeff) (offset : ℕ),
      Poly.val ((List.zipIdx gs offset).map fun (c, j) => (List.replicate j k, [c])) α n =
      (MvPolynomial.X (⟨k, hk⟩ : Fin n)) ^ offset *
        Polynomial.aeval (MvPolynomial.X (⟨k, hk⟩ : Fin n))
          ((Coeff.val gs).map (algebraMap ℚ K)) := by
    intro gs
    induction gs with
    | nil =>
      intro offset
      simp [polyVal_nil', Coeff.val_nil]
    | cons r rs ih =>
      intro offset
      rw [List.zipIdx_cons, List.map_cons, polyVal_cons', monVal'_replicate hk offset,
        ih (offset + 1), Coeff.val_cons, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_mul, Polynomial.map_X, map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X, pow_succ']
      have hc : Coeff.eval ([r] : Coeff) α = algebraMap ℚ K (RatCode.val r) := by
        simp [Coeff.eval, RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
      rw [hc, MvPolynomial.algebraMap_eq]
      ring
  unfold univarToPoly
  simpa [pow_zero, one_mul] using haux g 0

/-! ## 1b. Complete polynomial equality (`polyEq`) and coefficient surjectivity -/

/-- Exact, sound AND complete equality test modulo `q` in `n` variables. -/
def polyEq (q : Coeff) (n : ℕ) (p₁ p₂ : Poly) : Bool :=
  (polySub q n p₁ p₂).isEmpty

private theorem lexLt_irrefl : ∀ m : List ℕ, lexLt m m = false
  | [] => rfl
  | x :: xs => by simp [lexLt, lexLt_irrefl xs]

private theorem lexLt_trans : ∀ m₁ m₂ m₃ : List ℕ,
    lexLt m₁ m₂ = true → lexLt m₂ m₃ = true → lexLt m₁ m₃ = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | [], [], _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | x :: xs, y :: ys, z :: zs, h₁, h₂ => by
    simp only [lexLt] at h₁ h₂ ⊢
    by_cases hxy : x < y
    · by_cases hyz : y < z
      · simp [show x < z by omega]
      · by_cases hzy : z < y
        · simp [hyz, hzy] at h₂
        · have : y = z := by omega
          subst this; simp [hxy]
    · by_cases hyx : y < x
      · simp [hxy, hyx] at h₁
      · have : x = y := by omega
        subst this
        simp only [hxy, ↓reduceIte] at h₁
        by_cases hxz : x < z
        · simp [hxz]
        · by_cases hzx : z < x
          · simp [hxz, hzx] at h₂
          · simp only [hxz, hzx, ↓reduceIte] at h₂ ⊢
            exact lexLt_trans xs ys zs h₁ h₂

private theorem lexLt_trichotomy : ∀ m₁ m₂ : List ℕ,
    lexLt m₁ m₂ = true ∨ m₁ = m₂ ∨ lexLt m₂ m₁ = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | x :: xs, y :: ys => by
    by_cases hxy : x < y
    · exact Or.inl (by simp [lexLt, hxy])
    · by_cases hyx : y < x
      · exact Or.inr (Or.inr (by simp [lexLt, hyx]))
      · have : x = y := by omega
        subst this
        rcases lexLt_trichotomy xs ys with h | h | h
        · exact Or.inl (by simp [lexLt, h])
        · exact Or.inr (Or.inl (by rw [h]))
        · exact Or.inr (Or.inr (by simp [lexLt, h]))

private noncomputable def monToFinsupp (n : ℕ) (m : List ℕ) : Fin n →₀ ℕ :=
  (m.map fun i => if h : i < n then Finsupp.single ⟨i, h⟩ 1 else 0).sum

private theorem monVal'_eq_monomial {K : Type} [Field K] (n : ℕ) (m : List ℕ)
    (hb : m.all (· < n) = true) :
    monVal' (K := K) n m = MvPolynomial.monomial (monToFinsupp n m) 1 := by
  induction m with
  | nil =>
    rw [monVal'_nil, monToFinsupp, List.map_nil, List.sum_nil]
    simp [MvPolynomial.monomial_zero']
  | cons i m ih =>
    have hi : i < n := by simpa using (List.all_eq_true.mp hb) i (by simp)
    have hm : m.all (· < n) = true := List.all_eq_true.mpr fun x hx =>
      (List.all_eq_true.mp hb) x (by simp [hx])
    rw [monVal'_cons, ih hm, dite_eq_left hi, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    simp [monToFinsupp, hi]

private theorem monToFinsupp_eq_imp_eq {n : ℕ} {m₁ m₂ : List ℕ}
    (hs₁ : m₁.Pairwise (· ≤ ·)) (hs₂ : m₂.Pairwise (· ≤ ·))
    (hb₁ : m₁.all (· < n) = true) (hb₂ : m₂.all (· < n) = true)
    (heq : monToFinsupp n m₁ = monToFinsupp n m₂) : m₁ = m₂ := by
  have hcount : ∀ (m : List ℕ) (a : ℕ) (ha : a < n),
      monToFinsupp n m ⟨a, ha⟩ = m.count a := by
    intro m a ha
    induction m with
    | nil => simp [monToFinsupp]
    | cons i m ih =>
      rw [monToFinsupp, List.map_cons, List.sum_cons, Finsupp.add_apply,
        show (List.map _ m).sum = monToFinsupp n m from rfl, ih]
      by_cases hi : i < n
      · rw [dite_eq_left hi]
        by_cases hia : i = a
        · subst hia
          rw [Finsupp.single_eq_same, List.count_cons_self, add_comm]
        · have hne : (⟨i, hi⟩ : Fin n) ≠ ⟨a, ha⟩ := fun h => hia (congrArg Fin.val h)
          rw [Finsupp.single_eq_of_ne hne.symm, zero_add, List.count_cons_of_ne hia]
      · simp only [dite_eq_right hi, Finsupp.zero_apply, zero_add]
        exact (List.count_cons_of_ne (show i ≠ a from fun h => hi (h ▸ ha))).symm
  have hperm : m₁.Perm m₂ := List.perm_iff_count.mpr fun a => by
    by_cases ha : a < n
    · rw [← hcount m₁ a ha, ← hcount m₂ a ha, heq]
    · have h1 : a ∉ m₁ := fun hm => ha (by simpa using (List.all_eq_true.mp hb₁) a hm)
      have h2 : a ∉ m₂ := fun hm => ha (by simpa using (List.all_eq_true.mp hb₂) a hm)
      rw [List.count_eq_zero.mpr h1, List.count_eq_zero.mpr h2]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hs₁ hs₂

private theorem insertNat_mem (a : ℕ) : ∀ (ys : List ℕ) (w : ℕ),
    w ∈ insertNat a ys → w = a ∨ w ∈ ys
  | [], w, hw => Or.inl (by simpa [insertNat] using hw)
  | u :: us, w, hw => by
    simp only [insertNat] at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by simp [h])
    · rcases List.mem_cons.mp hw with rfl | h
      · exact Or.inr (by simp)
      · rcases insertNat_mem a us w h with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr (by simp [h'])

private theorem insertTerm_mem (m : List ℕ) (c : Coeff) : ∀ (p : Poly) (t : List ℕ × Coeff),
    t ∈ insertTerm m c p → t.1 = m ∨ t ∈ p
  | [], t, ht => by
    simp only [insertTerm] at ht
    by_cases hz : coeffIsZero c = true
    · simp [hz] at ht
    · simp [hz] at ht; subst ht; exact Or.inl rfl
  | (m', c') :: rest, t, ht => by
    simp only [insertTerm] at ht
    by_cases heq : (m == m') = true
    · simp only [heq] at ht
      by_cases hz : coeffIsZero (coeffTrim (coeffAdd c c')) = true
      · simp [hz] at ht; exact Or.inr (by simp [ht])
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact Or.inl (beq_iff_eq.mp heq).symm
        · exact Or.inr (by simp [h])
    · simp only [heq] at ht
      by_cases hlt : lexLt m m' = true
      · simp only [hlt] at ht
        by_cases hz : coeffIsZero c = true
        · simp [hz] at ht; exact Or.inr (List.mem_cons.mpr ht)
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at ht
          rcases List.mem_cons.mp ht with rfl | h
          · exact Or.inl rfl
          · exact Or.inr h
      · simp only [hlt] at ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact Or.inr (by simp)
        · rcases insertTerm_mem m c rest t h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by simp [h'])

private theorem sortMon_pairwise : ∀ m : List ℕ, (sortMon m).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => by
    have hins : ∀ (a : ℕ) (ys : List ℕ), ys.Pairwise (· ≤ ·) →
        (insertNat a ys).Pairwise (· ≤ ·) := by
      intro a ys hys
      induction ys with
      | nil => simp [insertNat]
      | cons y ys ih =>
        rw [List.pairwise_cons] at hys
        simp only [insertNat]
        split
        · rename_i hle
          rw [List.pairwise_cons]
          exact ⟨fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hle
            · exact hle.trans (hys.1 z hz'),
            List.pairwise_cons.mpr hys⟩
        · rename_i hnot
          rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, ih hys.2⟩
          rcases insertNat_mem a ys z hz with rfl | hz'
          · omega
          · exact hys.1 z hz'
    exact hins x (sortMon xs) (sortMon_pairwise xs)

/-- Invariant for canonicalized term lists produced by `polyNorm`. -/
private def PolyNormInv (q : Coeff) (n : ℕ) (p : Poly) : Prop :=
  p.Pairwise (fun t₁ t₂ => lexLt t₁.1 t₂.1 = true) ∧
  ∀ t ∈ p, t.1.Pairwise (· ≤ ·) ∧ t.1.all (· < n) = true ∧
    coeffIsZero t.2 = false ∧ (Coeff.val t.2).degree < (Coeff.val q).degree

private theorem insertTerm_inv {q : Coeff} {n : ℕ} {m : List ℕ} {c : Coeff} {p : Poly}
    (hm_sort : m.Pairwise (· ≤ ·)) (hm_bnd : m.all (· < n) = true)
    (hc_deg : (Coeff.val c).degree < (Coeff.val q).degree)
    (hp : PolyNormInv q n p) :
    PolyNormInv q n (insertTerm m c p) := by
  induction p with
  | nil =>
    simp only [insertTerm]
    by_cases hz : coeffIsZero c = true
    · simp [hz, PolyNormInv]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨List.pairwise_singleton _ _, ?_⟩
      intro t ht
      rw [List.mem_singleton] at ht; subst ht
      exact ⟨hm_sort, hm_bnd, Bool.eq_false_iff.mpr hz, hc_deg⟩
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    have hpw := List.pairwise_cons.mp hp.1
    have hhd := hp.2 (m', c') (by simp)
    have htl : PolyNormInv q n tl := ⟨hpw.2, fun t ht => hp.2 t (by simp [ht])⟩
    simp only [insertTerm]
    by_cases heq : (m == m') = true
    · have : m = m' := beq_iff_eq.mp heq
      subst this
      simp only [beq_self_eq_true]
      by_cases hz : coeffIsZero (coeffTrim (coeffAdd c c')) = true
      · simp [hz]; exact htl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]
        refine ⟨List.pairwise_cons.mpr hpw, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · refine ⟨hm_sort, hm_bnd, Bool.eq_false_iff.mpr hz, ?_⟩
          rw [coeffTrim_val, coeffAdd_val]
          exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hc_deg hhd.2.2.2)
        · exact htl.2 t ht'
    · simp only [heq]
      by_cases hlt : lexLt m m' = true
      · simp only [hlt]
        by_cases hz : coeffIsZero c = true
        · simp [hz]; exact hp
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          refine ⟨List.pairwise_cons.mpr ⟨fun t ht => ?_, hp.1⟩, ?_⟩
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact hlt
            · exact lexLt_trans m m' t.1 hlt (hpw.1 t ht')
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact ⟨hm_sort, hm_bnd, Bool.eq_false_iff.mpr hz, hc_deg⟩
            · exact hp.2 t ht'
      · simp only [hlt]
        have hih := ih htl
        refine ⟨List.pairwise_cons.mpr ⟨fun t ht => ?_, hih.1⟩, ?_⟩
        · rcases insertTerm_mem m c tl t ht with hm' | ht'
          · rw [hm']
            rcases lexLt_trichotomy m m' with h | h | h
            · exact absurd h hlt
            · exact absurd (beq_iff_eq.mpr h) heq
            · exact h
          · exact hpw.1 t ht'
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hhd
          · exact hih.2 t ht'

private theorem polyNorm_inv {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p : Poly) :
    PolyNormInv q n (polyNorm q n p) := by
  have hqne : Coeff.val q ≠ 0 := by
    rw [hq.1]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  induction p with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons t ts ih =>
    unfold polyNorm
    simp only [List.foldr_cons]
    by_cases hb : t.1.all (· < n) = true
    · simp only [hb, ↓reduceIte]
      have hsort_bnd : (sortMon t.1).all (· < n) = true := by
        rw [List.all_eq_true] at hb ⊢
        intro x hx; exact hb x ((sortMon_perm t.1).subset hx)
      exact insertTerm_inv (sortMon_pairwise t.1) hsort_bnd
        (coeffMod_dvd_and_degree hqne).2 ih
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem polyNorm_eq_nil_iff {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p : Poly) :
    polyNorm q n p = [] ↔ p.val α n = 0 := by
  constructor
  · intro h
    rw [← polyNorm_val hq n p, h, polyVal_nil']
  · intro hval
    rw [← polyNorm_val hq n p] at hval
    have hinv := polyNorm_inv hq n p
    cases hp : polyNorm q n p with
    | nil => rfl
    | cons hd tl =>
      exfalso
      rw [hp] at hval hinv
      rcases hd with ⟨m, c⟩
      have hmc := hinv.2 (m, c) (by simp)
      have hpw := List.pairwise_cons.mp hinv.1
      have hcoeff_tl : MvPolynomial.lcoeff K (monToFinsupp n m) (Poly.val tl α n) = 0 := by
        have : ∀ rest : Poly,
            (∀ t ∈ rest, t.1.Pairwise (· ≤ ·) ∧ t.1.all (· < n) = true ∧ lexLt m t.1 = true) →
            MvPolynomial.lcoeff K (monToFinsupp n m) (Poly.val rest α n) = 0 := by
          intro rest hrest
          induction rest with
          | nil => simp [polyVal_nil']
          | cons r rs ihr =>
            have hr := hrest r (by simp)
            rw [polyVal_cons', map_add, ihr (fun t ht => hrest t (by simp [ht])), add_zero]
            have hne : monToFinsupp n r.1 ≠ monToFinsupp n m := by
              intro heq
              have := monToFinsupp_eq_imp_eq hr.1 hmc.1 hr.2.1 hmc.2.1 heq
              rw [this, lexLt_irrefl] at hr
              exact Bool.false_ne_true hr.2.2
            rw [monVal'_eq_monomial n r.1 hr.2.1, MvPolynomial.C_mul_monomial, mul_one,
              MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial, ite_eq_right hne]
        exact this tl fun t ht =>
          ⟨(hinv.2 t (by simp [ht])).1, (hinv.2 t (by simp [ht])).2.1, hpw.1 t ht⟩
      have hcoeff : MvPolynomial.lcoeff K (monToFinsupp n m) (Poly.val ((m, c) :: tl) α n) =
          Coeff.eval c α := by
        rw [polyVal_cons', map_add, hcoeff_tl, add_zero, monVal'_eq_monomial n m hmc.2.1,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.lcoeff_apply,
          MvPolynomial.coeff_monomial, ite_eq_left rfl]
      rw [hval, map_zero] at hcoeff
      have hc_eq0 : Coeff.eval c α = 0 := hcoeff.symm
      rw [Coeff.eval_eq, ← minpoly.dvd_iff, ← hq.1] at hc_eq0
      have hc_nz : Coeff.val c ≠ 0 := by
        intro h0; exact Bool.false_ne_true (hmc.2.2.1.symm.trans ((coeffIsZero_iff c).mpr h0))
      have hle := Polynomial.degree_le_of_dvd hc_eq0 hc_nz
      exact not_lt_of_ge hle hmc.2.2.2

theorem polyEq_iff {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p₁ p₂ : Poly) :
    polyEq q n p₁ p₂ = true ↔ p₁.val α n = p₂.val α n := by
  unfold polyEq polySub
  rw [List.isEmpty_iff, polyNorm_eq_nil_iff hq]
  have hsub : (p₁ ++ polyNeg p₂).val α n = p₁.val α n - p₂.val α n := by
    have := polySub_val hq n p₁ p₂
    rwa [polySub, polyNorm_val hq] at this
  rw [hsub, sub_eq_zero]

/-- Every element of `K = ℚ(α)` is represented by some `Coeff`. -/
theorem exists_coeff_eval_eq {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) (a : K) :
    ∃ c : Coeff, Coeff.eval c α = a := by
  have henc : ∀ f : Polynomial ℚ, ∃ c : Coeff, Coeff.val c = f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁; obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨coeffAdd c₁ c₂, by rw [coeffAdd_val, hc₁, hc₂]⟩
    | monomial k r =>
      refine ⟨coeffShift k [(r.num, r.den)], ?_⟩
      rw [coeffShift_val, Coeff.val_cons, Coeff.val_nil, mul_zero, add_zero, mul_comm,
        Polynomial.C_mul_X_pow_eq_monomial]
      have hrc : RatCode.val (r.num, r.den) = r := by
        simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, Rat.num_div_den]
      rw [hrc]
  have hmem : a ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by rw [hq.2]; trivial
  rw [IntermediateField.mem_adjoin_simple_iff] at hmem
  obtain ⟨f, g, rfl⟩ := hmem
  obtain ⟨cf, hcf⟩ := henc f
  obtain ⟨cg, hcg⟩ := henc g
  by_cases hg0 : Polynomial.aeval α g = 0
  · refine ⟨[], by simp [Coeff.eval, hg0]⟩
  · have hcg_ne : Coeff.eval cg α ≠ 0 := by rw [Coeff.eval_eq, hcg]; exact hg0
    refine ⟨coeffMul cf (coeffInv q cg), ?_⟩
    rw [Coeff.eval_eq, coeffMul_val, map_mul, ← Coeff.eval_eq, ← Coeff.eval_eq,
      show Coeff.eval cf α = Polynomial.aeval α f by rw [Coeff.eval_eq, hcf]]
    have hinv : Coeff.eval (coeffInv q cg) α = (Polynomial.aeval α g)⁻¹ := by
      have hm := coeffInv_eval_mul hq hcg_ne
      rw [Coeff.eval_eq, hcg] at hm
      exact eq_inv_of_mul_eq_one_right hm
    rw [hinv, div_eq_mul_inv]

/-! ## 2. Ideal membership & radical witnesses (reusable in `NullstellensatzElim`) -/

/-- Witness that `p ^ m = ∑ q_j * g_j` (literal ideal membership when `m = 1`). -/
abbrev IdealWit := ℕ × List Poly

/-- Check `p ^ m = ∑ q_j * g_j` modulo `q` in `n` variables. -/
def checkIdealMem (q : Coeff) (n : ℕ) (gs : List Poly) (p : Poly) (w : IdealWit) : Bool :=
  let (m, qs) := w
  (gs.length == qs.length) &&
  polyEq q n (polyPow q n p m) (polyDot q n qs gs)

/-- Literal ideal membership witness `p = ∑ q_j * g_j` (for Kähler differentials). -/
abbrev LinIdealWit := List Poly

/-- Check `p = ∑ q_j * g_j` modulo `q` in `n` variables. -/
def checkLinIdealMem (q : Coeff) (n : ℕ) (gs : List Poly) (p : Poly) (qs : LinIdealWit) : Bool :=
  (gs.length == qs.length) &&
  polyEq q n p (polyDot q n qs gs)

private theorem ideal_list_sum_mem {R : Type} [CommRing R] (I : Ideal R) :
    ∀ xs : List R, (∀ x ∈ xs, x ∈ I) → xs.sum ∈ I
  | [], _ => I.zero_mem
  | x :: xs, h => I.add_mem (h x (by simp)) (ideal_list_sum_mem I xs fun y hy => h y (by simp [hy]))

theorem checkLinIdealMem_sound {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) {n : ℕ}
    {gs : List Poly} {p : Poly} {qs : LinIdealWit}
    (h : checkLinIdealMem q n gs p qs = true) :
    p.val α n ∈ Ideal.span ((fun g : Poly => g.val α n) '' {g | g ∈ gs}) := by
  simp only [checkLinIdealMem, Bool.and_eq_true, beq_iff_eq] at h
  have heq : p.val α n = (polyDot q n qs gs).val α n := (polyEq_iff hq n _ _).mp h.2
  rw [heq, polyDot_val hq]
  apply ideal_list_sum_mem
  intro x hx
  obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hx
  have hmem : pg.2 ∈ gs := (List.of_mem_zip hpg).2
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨pg.2, hmem, rfl⟩)

theorem checkIdealMem_sound {K : Type} [Field K] [NumberField K]
    {q : Coeff} {α : K} (hq : q.Represents α) {n : ℕ}
    {gs : List Poly} {p : Poly} {w : IdealWit}
    (h : checkIdealMem q n gs p w = true) :
    p.val α n ∈ (Ideal.span ((fun g : Poly => g.val α n) '' {g | g ∈ gs})).radical := by
  simp only [checkIdealMem, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨w.1, ?_⟩
  have heq : (polyPow q n p w.1).val α n = (polyDot q n w.2 gs).val α n :=
    (polyEq_iff hq n _ _).mp h.2
  rw [← polyPow_val hq n p w.1, heq, polyDot_val hq]
  apply ideal_list_sum_mem
  intro x hx
  obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hx
  have hmem : pg.2 ∈ gs := (List.of_mem_zip hpg).2
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨pg.2, hmem, rfl⟩)

/-! ## 3. Kähler differential relation witness -/

/-- Witness that `∑_{k<n} a_k dX_k = ∑_j b_j d(g_j) + ∑_{j,k} c_{j,k} g_j dX_k`. -/
abbrev DiffRelWit := List Poly × List (List Poly)

/-- Check `a_k = ∑_j b_j * ∂_k g_j + ∑_j c_{j,k} * g_j` for each `k < n`. -/
def checkDiffRel (q : Coeff) (n : ℕ) (gs : List Poly) (as : List Poly) (w : DiffRelWit) : Bool :=
  let (bs, cs) := w
  (as.length == n) &&
  (bs.length == gs.length) &&
  (cs.length == n) &&
  ((List.range n).all fun k =>
    let ak := as.getD k []
    let ck := cs.getD k []
    let dgs := gs.map (polyPartialDeriv k)
    let rhs := polyAdd q n (polyDot q n bs dgs) (polyDot q n ck gs)
    (ck.length == gs.length) && polyEq q n ak rhs)

/-! ## 4. Homogenization evaluation and differential relation soundness/completeness -/

theorem polyMaxDeg_ge {p : Poly} {t : List ℕ × Coeff} (ht : t ∈ p) :
    t.1.length ≤ polyMaxDeg p := by
  induction p with
  | nil => cases ht
  | cons hd tl ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem monVal'_append {K : Type} [Field K] (n : ℕ) (m₁ m₂ : List ℕ) :
    monVal' (K := K) n (m₁ ++ m₂) = monVal' n m₁ * monVal' n m₂ := by
  simp [monVal', List.map_append, List.prod_append]

private theorem monVal'_perm {K : Type} [Field K] (n : ℕ) {m₁ m₂ : List ℕ} (h : m₁.Perm m₂) :
    monVal' (K := K) n m₁ = monVal' n m₂ :=
  (h.map _).prod_eq

/-- Evaluating `polyHomogAt j D p` at a scaled vector `u` with `u j ≠ 0` equals
`(u j)^D * p(u / u j)`. -/
theorem polyHomogAt_eval₂ {K R : Type} [Field K] [CommRing R] (f : K →+* R)
    (α : K) {n j D : ℕ} (hj : j < n) (p : Poly) (hD : polyMaxDeg p ≤ D)
    (u v : Fin n → R) (hscale : ∀ k : Fin n, u k = u ⟨j, hj⟩ * v k) :
    MvPolynomial.eval₂Hom f u ((polyHomogAt j D p).val α n) =
      u ⟨j, hj⟩ ^ D * MvPolynomial.eval₂Hom f v (p.val α n) := by
  induction p with
  | nil => simp [polyHomogAt, polyVal_nil']
  | cons t ts ih =>
    have ht : t.1.length ≤ D := (polyMaxDeg_ge (by simp)).trans hD
    have hts : polyMaxDeg ts ≤ D := le_trans (le_max_right _ _) hD
    rw [polyHomogAt, List.map_cons, polyVal_cons', polyVal_cons', map_add, map_add, mul_add]
    have htail : MvPolynomial.eval₂Hom f u (Poly.val (ts.map fun (m, c) =>
        (sortMon (m ++ List.replicate (D - m.length) j), c)) α n) =
        u ⟨j, hj⟩ ^ D * MvPolynomial.eval₂Hom f v (Poly.val ts α n) := ih hts
    rw [htail]
    congr 1
    rcases t with ⟨m, c⟩
    dsimp only []
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
      monVal'_perm n (sortMon_perm _), monVal'_append, monVal'_replicate hj (D - m.length),
      map_mul, map_pow, MvPolynomial.eval₂Hom_X']
    have hmon : ∀ l : List ℕ,
        MvPolynomial.eval₂Hom f u (monVal' n l) =
          u ⟨j, hj⟩ ^ l.length * MvPolynomial.eval₂Hom f v (monVal' n l) := by
      intro l
      induction l with
      | nil => simp [monVal'_nil]
      | cons a l ihl =>
        rw [monVal'_cons, map_mul, map_mul, ihl, List.length_cons, pow_succ']
        by_cases ha : a < n
        · rw [dite_eq_left ha, MvPolynomial.eval₂Hom_X',
            MvPolynomial.eval₂Hom_X', hscale ⟨a, ha⟩]
          ring
        · rw [dite_eq_right ha, map_zero, map_zero]
          ring
    rw [hmon m]
    have hpow : u ⟨j, hj⟩ ^ m.length * u ⟨j, hj⟩ ^ (D - m.length) = u ⟨j, hj⟩ ^ D := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    calc f (Coeff.eval c α) * (u ⟨j, hj⟩ ^ m.length * MvPolynomial.eval₂Hom f v (monVal' n m) *
            u ⟨j, hj⟩ ^ (D - m.length))
        = (u ⟨j, hj⟩ ^ m.length * u ⟨j, hj⟩ ^ (D - m.length)) *
            (f (Coeff.eval c α) * MvPolynomial.eval₂Hom f v (monVal' n m)) := by ring
      _ = u ⟨j, hj⟩ ^ D * (f (Coeff.eval c α) * MvPolynomial.eval₂Hom f v (monVal' n m)) := by
            rw [hpow]

/-- Exact description of the kernel of `KaehlerDifferential.map K K[X] B` for a
surjective `K`-algebra map `φ : K[X] →ₐ[K] B` with kernel `I = Ideal.span gs`. -/
theorem ker_kaehler_map_le {K B : Type} [Field K] [CommRing B] [Algebra K B]
    {n : ℕ} (φ : MvPolynomial (Fin n) K →ₐ[K] B) (hsurj : Function.Surjective φ)
    {gs : List Poly} (α : K)
    (hI : RingHom.ker φ.toRingHom = Ideal.span ((fun g : Poly => g.val α n) '' {g | g ∈ gs}))
    (as : List Poly) (_hlen : as.length = n)
    (hker : (∑ k : Fin n,
        φ ((as.getD k.val []).val α n) • KaehlerDifferential.D K B (φ (MvPolynomial.X k))) = 0) :
    ∃ (bs : Fin gs.length → MvPolynomial (Fin n) K)
      (cs : Fin n → Fin gs.length → MvPolynomial (Fin n) K),
      ∀ k : Fin n,
        (as.getD k.val []).val α n =
          ∑ j : Fin gs.length, bs j * MvPolynomial.pderiv k ((gs.get j).val α n) +
          ∑ j : Fin gs.length, cs k j * (gs.get j).val α n := by
  let R := MvPolynomial (Fin n) K
  let I : Ideal R := RingHom.ker φ.toRingHom
  let N : Submodule R Ω[R⁄K] :=
    (I • ⊤) ⊔ Submodule.span R ((KaehlerDifferential.D K R) '' (I : Set R))
  let M := Ω[R⁄K] ⧸ N
  have hIN : ∀ r ∈ I, ∀ m : M, r • m = 0 := by
    intro r hr m
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective N m
    change Submodule.Quotient.mk (r • w) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Submodule.smul_mem_smul hr Submodule.mem_top)
  let σ : B → R := fun b => (hsurj b).choose
  have hσ : ∀ b, φ (σ b) = b := fun b => (hsurj b).choose_spec
  have hsmul_wd : ∀ r₁ r₂ : R, φ r₁ = φ r₂ → ∀ m : M, r₁ • m = r₂ • m := by
    intro r₁ r₂ h m
    have hmem : r₁ - r₂ ∈ I := by
      change φ (r₁ - r₂) = 0; rw [map_sub, h, sub_self]
    have := hIN (r₁ - r₂) hmem m
    rwa [sub_smul, sub_eq_zero] at this
  let modB : Module B M :=
    { smul := fun b m => σ b • m
      one_smul := fun m => by
        change σ 1 • m = m
        rw [hsmul_wd (σ 1) 1 (by rw [hσ, map_one]), one_smul]
      mul_smul := fun b₁ b₂ m => by
        change σ (b₁ * b₂) • m = σ b₁ • (σ b₂ • m)
        rw [hsmul_wd (σ (b₁ * b₂)) (σ b₁ * σ b₂) (by rw [hσ, map_mul, hσ, hσ]), mul_smul]
      smul_zero := fun b => smul_zero (σ b)
      smul_add := fun b m₁ m₂ => smul_add (σ b) m₁ m₂
      add_smul := fun b₁ b₂ m => by
        change σ (b₁ + b₂) • m = σ b₁ • m + σ b₂ • m
        rw [hsmul_wd (σ (b₁ + b₂)) (σ b₁ + σ b₂) (by rw [hσ, map_add, hσ, hσ]), add_smul]
      zero_smul := fun m => by
        change σ 0 • m = 0
        rw [hsmul_wd (σ 0) 0 (by rw [hσ, map_zero]), zero_smul] }
  let := modB
  have htower : IsScalarTower K B M := IsScalarTower.of_algebraMap_smul fun c m => by
    change σ (algebraMap K B c) • m = c • m
    rw [hsmul_wd (σ (algebraMap K B c)) (algebraMap K R c) (by rw [hσ, φ.commutes]),
      algebraMap_smul]
  let := htower
  have hD_wd : ∀ r₁ r₂ : R, φ r₁ = φ r₂ →
      N.mkQ (KaehlerDifferential.D K R r₁) = N.mkQ (KaehlerDifferential.D K R r₂) := by
    intro r₁ r₂ h
    rw [← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨r₁ - r₂, by
      change φ (r₁ - r₂) = 0; rw [map_sub, h, sub_self], rfl⟩)
  let δ : Derivation K B M :=
    { toFun := fun b => N.mkQ (KaehlerDifferential.D K R (σ b))
      map_add' := fun b₁ b₂ => by
        rw [hD_wd (σ (b₁ + b₂)) (σ b₁ + σ b₂) (by rw [hσ, map_add, hσ, hσ]), map_add, map_add]
      map_smul' := fun c b => by
        rw [hD_wd (σ (c • b)) (c • σ b) (by rw [hσ, map_smul, hσ]),
          (KaehlerDifferential.D K R).map_smul,
          ← algebraMap_smul R c, map_smul, algebraMap_smul]
        rfl
      map_one_eq_zero' := by
        change N.mkQ (KaehlerDifferential.D K R (σ 1)) = 0
        rw [hD_wd (σ 1) 1 (by rw [hσ, map_one]), (KaehlerDifferential.D K R).map_one_eq_zero,
          map_zero]
      leibniz' := fun b₁ b₂ => by
        change N.mkQ (KaehlerDifferential.D K R (σ (b₁ * b₂))) =
          b₁ • N.mkQ (KaehlerDifferential.D K R (σ b₂)) +
          b₂ • N.mkQ (KaehlerDifferential.D K R (σ b₁))
        rw [hD_wd (σ (b₁ * b₂)) (σ b₁ * σ b₂) (by rw [hσ, map_mul, hσ, hσ]),
          (KaehlerDifferential.D K R).leibniz, map_add, map_smul, map_smul]
        rfl }
  let ψ : Ω[B⁄K] →ₗ[B] M := δ.liftKaehlerDifferential
  have hψ_D : ∀ r : R, ψ (KaehlerDifferential.D K B (φ r)) = N.mkQ (KaehlerDifferential.D K R r) := by
    intro r
    rw [Derivation.liftKaehlerDifferential_comp_D]
    exact hD_wd (σ (φ r)) r (hσ (φ r))
  let w : Ω[R⁄K] := ∑ k : Fin n, ((as.getD k.val []).val α n) • KaehlerDifferential.D K R (MvPolynomial.X k)
  have hw_zero : N.mkQ w = 0 := by
    have : N.mkQ w = ψ (∑ k : Fin n,
        φ ((as.getD k.val []).val α n) • KaehlerDifferential.D K B (φ (MvPolynomial.X k))) := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [map_smul, map_smul, hψ_D]
      exact (hsmul_wd (σ (φ _)) _ (hσ _) _).symm
    rw [this, hker, map_zero]
  have hw_mem : w ∈ N := by rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw_zero
  -- Decompose `N = (I • ⊤) ⊔ span(D '' I) = (I • ⊤) ⊔ span{D (gs.get j)}`.
  have hN_le : N ≤ (I • ⊤) ⊔ Submodule.span R
      (Set.range fun j : Fin gs.length => KaehlerDifferential.D K R ((gs.get j).val α n)) := by
    apply sup_le le_sup_left
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hf' : f ∈ Ideal.span ((fun g : Poly => g.val α n) '' {g | g ∈ gs}) := hI ▸ hf
    refine Submodule.span_induction
      (p := fun x _ => KaehlerDifferential.D K R x ∈
        (I • ⊤) ⊔ Submodule.span R (Set.range fun j : Fin gs.length =>
          KaehlerDifferential.D K R ((gs.get j).val α n))) ?_ ?_ ?_ ?_ hf'
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hg
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r x hx ih
      have hxI : x ∈ I := by change x ∈ RingHom.ker φ.toRingHom; rwa [hI]
      rw [smul_eq_mul, (KaehlerDifferential.D K R).leibniz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ r ih)
        (Submodule.mem_sup_left (Submodule.smul_mem_smul hxI Submodule.mem_top))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hN_le hw_mem)
  -- Express `v` as `∑ bs j • D (gs.get j)`.
  have hv_eq : ∃ bs : Fin gs.length → R,
      v = ∑ j : Fin gs.length, bs j • KaehlerDifferential.D K R ((gs.get j).val α n) := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨bs, hbs⟩ := hv
    exact ⟨bs, hbs.symm⟩
  obtain ⟨bs, rfl⟩ := hv_eq
  -- Read off the `k`-th basis coordinate of `u = w - v ∈ I • ⊤`.
  have hcoord_mem : ∀ k : Fin n,
      (KaehlerDifferential.mvPolynomialBasis K (Fin n)).repr u k ∈ I := by
    refine Submodule.smul_induction_on hu ?_ ?_
    · intro r hr x _ k
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact I.mul_mem_right _ hr
    · intro x y hx hy k
      rw [map_add, Finsupp.add_apply]
      exact I.add_mem (hx k) (hy k)
  have hcs_ex : ∀ k : Fin n, ∃ cs : Fin gs.length → R,
      (KaehlerDifferential.mvPolynomialBasis K (Fin n)).repr u k =
        ∑ j : Fin gs.length, cs j * (gs.get j).val α n := by
    intro k
    have hk : (KaehlerDifferential.mvPolynomialBasis K (Fin n)).repr u k ∈
        Ideal.span (Set.range fun j : Fin gs.length => (gs.get j).val α n) := by
      have : Set.range (fun j : Fin gs.length => (gs.get j).val α n) =
          (fun g : Poly => g.val α n) '' {g | g ∈ gs} := by
        ext x; constructor
        · rintro ⟨j, rfl⟩; exact ⟨gs.get j, List.get_mem _ _, rfl⟩
        · rintro ⟨g, hg, rfl⟩; obtain ⟨j, rfl⟩ := List.get_of_mem hg; exact ⟨j, rfl⟩
      rw [this, ← hI]; exact hcoord_mem k
    rw [Submodule.mem_span_range_iff_exists_fun] at hk
    obtain ⟨cs, hcs⟩ := hk
    exact ⟨cs, by simpa [smul_eq_mul] using hcs.symm⟩
  choose cs hcs using hcs_ex
  refine ⟨bs, cs, fun k => ?_⟩
  have hrepr := congrArg (fun z => (KaehlerDifferential.mvPolynomialBasis K (Fin n)).repr z k) huv
  have hw_k : (KaehlerDifferential.mvPolynomialBasis K (Fin n)).repr w k =
      (as.getD k.val []).val α n := by
    simp only [w, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [KaehlerDifferential.mvPolynomialBasis_repr_D_X, Finsupp.single_eq_same, mul_one]
    · intro j _ hj
      rw [KaehlerDifferential.mvPolynomialBasis_repr_D_X, Finsupp.single_eq_of_ne hj.symm, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hv_k : (KaehlerDifferential.mvPolynomialBasis K (Fin n)).repr
      (∑ j : Fin gs.length, bs j • KaehlerDifferential.D K R ((gs.get j).val α n)) k =
      ∑ j : Fin gs.length, bs j * MvPolynomial.pderiv k ((gs.get j).val α n) := by
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro j _
    congr 1
    exact KaehlerDifferential.mvPolynomialBasis_repr_apply K (Fin n) ((gs.get j).val α n) k
  rw [map_add, Finsupp.add_apply, hcs k, hv_k, hw_k] at hrepr
  rw [← hrepr, add_comm]

/-! ## 5. Differential relation soundness and completeness -/

/-- Soundness of `checkDiffRel`: if `gs` vanish in `B` (under `φ : K[X] →ₐ[K] B`),
then `∑_{k<n} φ(a_k) • d(φ(X_k)) = 0` in `Ω[B/K]`. -/
theorem checkDiffRel_sound {K B : Type} [Field K] [NumberField K] [CommRing B] [Algebra K B]
    {q : Coeff} {α : K} (hq : q.Represents α) {n : ℕ}
    (φ : MvPolynomial (Fin n) K →ₐ[K] B)
    {gs as : List Poly} {w : DiffRelWit}
    (hgs : ∀ g ∈ gs, φ (g.val α n) = 0)
    (h : checkDiffRel q n gs as w = true) :
    (∑ k : Fin n,
      φ ((as.getD k.val []).val α n) • KaehlerDifferential.D K B (φ (MvPolynomial.X k))) = 0 := by
  rcases w with ⟨bs, cs⟩
  simp only [checkDiffRel, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨has_len, hbs_len⟩, hcs_len⟩, hall⟩ := h
  have hterm : ∀ k : Fin n,
      (as.getD k.val []).val α n =
        (polyDot q n bs (gs.map (polyPartialDeriv k.val))).val α n +
        (polyDot q n (cs.getD k.val []) gs).val α n := by
    intro k
    have hk := hall k.val k.isLt
    have := (polyEq_iff hq n _ _).mp hk.2
    rwa [polyAdd_val hq] at this
  have hdot_zero : ∀ k : Fin n, φ ((polyDot q n (cs.getD k.val []) gs).val α n) = 0 := by
    intro k
    rw [polyDot_val hq, map_list_sum]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hy
    rw [map_mul, hgs pg.2 (List.of_mem_zip hpg).2, mul_zero]
  have hsum_eq :
      (∑ k : Fin n, φ ((as.getD k.val []).val α n) • KaehlerDifferential.D K B (φ (MvPolynomial.X k))) =
      ∑ j : Fin gs.length, φ ((bs.getD j.val []).val α n) •
        (∑ k : Fin n, φ (MvPolynomial.pderiv k ((gs.get j).val α n)) •
          KaehlerDifferential.D K B (φ (MvPolynomial.X k))) := by
    have h1 : ∀ k : Fin n, φ ((as.getD k.val []).val α n) =
        ∑ j : Fin gs.length, φ ((bs.getD j.val []).val α n) *
          φ (MvPolynomial.pderiv k ((gs.get j).val α n)) := by
      intro k
      rw [hterm k, map_add, hdot_zero k, add_zero, polyDot_val hq]
      have hzip : ((List.zip bs (gs.map (polyPartialDeriv k.val))).map
          (fun pg => pg.1.val α n * pg.2.val α n)).sum =
          ∑ j : Fin gs.length, (bs.getD j.val []).val α n *
            (polyPartialDeriv k.val (gs.get j)).val α n := by
        have hlist : (List.zip bs (gs.map (polyPartialDeriv k.val))).map
            (fun pg => pg.1.val α n * pg.2.val α n) =
            List.ofFn (fun j : Fin gs.length => (bs.getD j.val []).val α n *
              (polyPartialDeriv k.val (gs.get j)).val α n) := by
          apply List.ext_getElem
          · simp [hbs_len]
          · intro j hj1 hj2
            have hj_b : j < bs.length := by simp at hj2; exact hbs_len ▸ hj2
            have hj_g : j < gs.length := by simpa using hj2
            simp [List.getElem_zip, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj_b]
        rw [hlist, List.sum_ofFn]
      rw [hzip, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_mul, polyPartialDeriv_val k.isLt]
    simp_rw [h1, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [Finset.smul_sum]
  rw [hsum_eq]
  apply Finset.sum_eq_zero; intro j _
  have hchain : ∀ p : MvPolynomial (Fin n) K,
      (∑ k : Fin n, φ (MvPolynomial.pderiv k p) • KaehlerDifferential.D K B (φ (MvPolynomial.X k))) =
      KaehlerDifferential.D K B (φ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
      rw [← MvPolynomial.algebraMap_eq, φ.commutes, (KaehlerDifferential.D K B).map_algebraMap]
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, add_smul, Finset.sum_add_distrib, ih₁, ih₂]
    | mul_X p i ih =>
      rw [map_mul, (KaehlerDifferential.D K B).leibniz, ← ih]
      simp_rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
        map_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum]
      congr 1
      · rw [Finset.sum_eq_single i]
        · simp [smul_eq_mul]
        · intro k _ hk; simp [smul_eq_mul, hk.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · apply Finset.sum_congr rfl; intro k _
        rw [smul_smul, smul_eq_mul, map_mul, mul_comm]
  rw [hchain, hgs (gs.get j) (List.get_mem _ _), map_zero, smul_zero]

/-- Completeness of `checkDiffRel`: from `ker_kaehler_map_le`, construct a `DiffRelWit`
accepted by `checkDiffRel`. -/
theorem exists_diffRelWit {K B : Type} [Field K] [NumberField K] [CommRing B] [Algebra K B]
    {q : Coeff} {α : K} (hq : q.Represents α) {n : ℕ}
    (φ : MvPolynomial (Fin n) K →ₐ[K] B) (hsurj : Function.Surjective φ)
    {gs : List Poly}
    (hI : RingHom.ker φ.toRingHom = Ideal.span ((fun g : Poly => g.val α n) '' {g | g ∈ gs}))
    (as : List Poly) (hlen : as.length = n)
    (hker : (∑ k : Fin n,
        φ ((as.getD k.val []).val α n) • KaehlerDifferential.D K B (φ (MvPolynomial.X k))) = 0) :
    ∃ w : DiffRelWit, checkDiffRel q n gs as w = true := by
  obtain ⟨bs_p, cs_p, hEq⟩ := ker_kaehler_map_le φ hsurj α hI as hlen hker
  have hrep_poly : ∀ p : MvPolynomial (Fin n) K, ∃ c : Poly, c.val α n = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have ha : a ∈ IntermediateField.adjoin ℚ {α} := by rw [hq.2]; trivial
      obtain ⟨c, hc⟩ := exists_coeff_eval_eq hq a
      exact ⟨polyConst c, by rw [polyConst_val, hc]⟩
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁; obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨polyAdd q n c₁ c₂, by rw [polyAdd_val hq, hc₁, hc₂]⟩
    | mul_X p k ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨polyMul q n c (polyVar k.val), by rw [polyMul_val hq, hc, polyVar_val α k.isLt]⟩
  choose bs_c hbs_c using fun j : Fin gs.length => hrep_poly (bs_p j)
  choose cs_c hcs_c using fun k : Fin n => fun j : Fin gs.length => hrep_poly (cs_p k j)
  let bs : List Poly := List.ofFn bs_c
  let cs : List (List Poly) := List.ofFn fun k : Fin n => List.ofFn (cs_c k)
  refine ⟨(bs, cs), ?_⟩
  simp only [checkDiffRel, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hlen, by simp [bs]⟩, by simp [cs]⟩, fun k hk => ?_⟩
  have hck : cs.getD k [] = List.ofFn (cs_c ⟨k, hk⟩) := by
    simp [cs, List.getD_eq_getElem?_getD, hk]
  refine ⟨by rw [hck, List.length_ofFn], ?_⟩
  apply (polyEq_iff hq n _ _).mpr
  rw [polyAdd_val hq, polyDot_val hq, polyDot_val hq]
  have hsum1 : ((List.zip bs (gs.map (polyPartialDeriv k))).map
      (fun pg => pg.1.val α n * pg.2.val α n)).sum =
      ∑ j : Fin gs.length, bs_p j * MvPolynomial.pderiv ⟨k, hk⟩ ((gs.get j).val α n) := by
    have hlist : (List.zip bs (gs.map (polyPartialDeriv k))).map
        (fun pg => pg.1.val α n * pg.2.val α n) =
        List.ofFn (fun j : Fin gs.length => bs_p j * MvPolynomial.pderiv ⟨k, hk⟩ ((gs.get j).val α n)) := by
      apply List.ext_getElem
      · simp [bs]
      · intro j hj1 hj2
        simp [bs, List.getElem_zip, hbs_c ⟨j, by simpa using hj2⟩, polyPartialDeriv_val hk]
    rw [hlist, List.sum_ofFn]
  have hsum2 : ((List.zip (cs.getD k []) gs).map
      (fun pg => pg.1.val α n * pg.2.val α n)).sum =
      ∑ j : Fin gs.length, cs_p ⟨k, hk⟩ j * (gs.get j).val α n := by
    rw [hck]
    have hlist : (List.zip (List.ofFn (cs_c ⟨k, hk⟩)) gs).map
        (fun pg => pg.1.val α n * pg.2.val α n) =
        List.ofFn (fun j : Fin gs.length => cs_p ⟨k, hk⟩ j * (gs.get j).val α n) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp [List.getElem_zip, hcs_c ⟨k, hk⟩ ⟨j, by simpa using hj2⟩]
    rw [hlist, List.sum_ofFn]
  rw [hsum1, hsum2, ← hEq ⟨k, hk⟩]

/-! ## 6. `CanonCert` data structure and computable checker -/

/-- Certificate for one principal open `D(q_l)` on a standard chart `U_i`.
All fields are nested `ℕ / ℤ / List / Prod` aliases for automatic `Primcodable`. -/
abbrev OpenCert :=
  (Poly × ℕ × ℕ × ℕ) ×                 -- (q_l, t_l, e_l, r_l)
  (List Poly × List DiffRelWit) ×      -- (u_l, uWits)
  (Poly × List (Coeff × IdealWit)) ×   -- (s0_l, s0Elim_l)
  (List Poly × IdealWit)               -- (ps_l, genWit)

/-- Certificate for one standard chart `U_i`: cover witness + list of `OpenCert`. -/
abbrev ChartCert := IdealWit × List OpenCert

/-- Full canonical-section certificate:
`(d, m), charts, glueWits`.
Here `glueWits` has entry for `(i, l, j, l')` containing `(s0GlueWit, psGlueWits)`. -/
abbrev CanonCert :=
  (ℕ × ℕ) × List ChartCert × List (List (List (List (IdealWit × List IdealWit))))

/-- The uniform gluing difference between `(chart i, open l)` and `(chart j, open l')`
for a section of `ω_X(d)` with numerators `pi, pj`, denominator powers `ri, rj`,
local parameter exponent `ei`, and `u`-vector `ui`. -/
def canonGlueDiff (q : Coeff) (n : ℕ) (idx : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    (ps : Poly × Poly × Poly × Poly × Poly × Poly) : Poly :=
  let d := idx.1
  let j := idx.2.1
  let t' := idx.2.2.1
  let ei := idx.2.2.2.1
  let ri := idx.2.2.2.2.1
  let rj := idx.2.2.2.2.2
  let qi := ps.1
  let qj := ps.2.1
  let ui_t' := ps.2.2.1
  let ui_j := ps.2.2.2.1
  let pi := ps.2.2.2.2.1
  let pj := ps.2.2.2.2.2
  let Dp := polyMaxDeg pj
  let Dq := polyMaxDeg qj
  let Phom := polyHomogAt j Dp pj
  let Qhom := polyHomogAt j Dq qj
  let jac := polySub q n (polyMul q n (polyVar j) ui_t') (polyMul q n (polyVar t') ui_j)
  let lhs := polyMul q n (polyMul q n pi (polyPow q n qi ei))
    (polyMul q n (polyPow q n Qhom rj) (polyVarPow j (Dp + 3)))
  let rhs := polyMul q n (polyMul q n Phom (polyPow q n qi ri))
    (polyMul q n jac (polyVarPow j (Dq * rj + d + 1)))
  polySub q n lhs rhs

/-- Check one `OpenCert` on chart `i`. -/
def checkOpenCert (qn : Coeff × ℕ) (dmi : ℕ × ℕ × ℕ) (Fs : List Poly) (oc : OpenCert) : Bool :=
  let q := qn.1
  let n := qn.2
  let d := dmi.1
  let m := dmi.2.1
  let i := dmi.2.2
  let ql := oc.1.1
  let tl := oc.1.2.1
  let el := oc.1.2.2.1
  let ul := oc.2.1.1
  let uWits := oc.2.1.2
  let s0l := oc.2.2.1.1
  let s0Elim := oc.2.2.1.2
  let psl := oc.2.2.2.1
  let genWit := oc.2.2.2.2
  let gs := chartGens q n i Fs
  let mons := (homogMonomials n d).map (polyDehomogenize i)
  let r := mons.length
  (tl < n) &&
  (ul.length == n) &&
  (uWits.length == n) &&
  ((List.range n).all fun k =>
    let as := (List.range n).map fun a =>
      let qe := if a == k then polyPow q n ql el else []
      let ut := if a == tl then polyNeg (ul.getD k []) else []
      polyAdd q n qe ut
    checkDiffRel q n gs as (uWits.getD k ([], []))) &&
  (s0Elim.length == n) &&
  ((List.range n).all fun k =>
    let ew := s0Elim.getD k ([], (0, []))
    (!coeffIsZero ew.1) && checkIdealMem q n (gs ++ [s0l]) (univarToPoly k ew.1) ew.2) &&
  (psl.length == m) &&
  (r ≤ m) &&
  ((List.range r).all fun k =>
    polyEq q n (psl.getD k []) (polyMul q n s0l (mons.getD k []))) &&
  checkIdealMem q n (gs ++ psl) ql genWit

/-- Check the full `CanonCert`. -/
def checkCanonCert (q : Coeff) (n : ℕ) (Fs : List Poly) (c : CanonCert) : Bool :=
  let d := c.1.1
  let m := c.1.2
  let charts := c.2.1
  let glue := c.2.2
  (charts.length == n) &&
  (glue.length == n) &&
  ((List.range n).all fun i =>
    let ci := charts.getD i ((0, []), [])
    let coverWit := ci.1
    let opens := ci.2
    let gs := chartGens q n i Fs
    let qs := opens.map (fun oc => oc.1.1)
    checkIdealMem q n (gs ++ qs) polyOne coverWit &&
    opens.all (checkOpenCert (q, n) (d, m, i) Fs) &&
    let gi := glue.getD i []
    (gi.length == opens.length) &&
    ((List.range opens.length).all fun l =>
      let oci := opens.getD l (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
      let qi := oci.1.1
      let ei := oci.1.2.2.1
      let ri := oci.1.2.2.2
      let ui := oci.2.1.1
      let s0i := oci.2.2.1.1
      let psi := oci.2.2.2.1
      let gil := gi.getD l []
      (gil.length == n) &&
      ((List.range n).all fun j =>
        let opensj := (charts.getD j ((0, []), [])).2
        let gilj := gil.getD j []
        (gilj.length == opensj.length) &&
        ((List.range opensj.length).all fun l' =>
          let ocj := opensj.getD l' (([], 0, 0, 0), ([], []), ([], []), ([], (0, [])))
          let qj := ocj.1.1
          let t' := ocj.1.2.1
          let rj := ocj.1.2.2.2
          let s0j := ocj.2.2.1.1
          let psj := ocj.2.2.2.1
          let gw := gilj.getD l' ((0, []), [])
          let s0Wit := gw.1
          let psWits := gw.2
          checkIdealMem q n gs
            (canonGlueDiff q n (0, j, t', ei, ri, rj) (qi, qj, ui.getD t' [], ui.getD j [], s0i, s0j)) s0Wit &&
          (psWits.length == m) &&
          ((List.range m).all fun a =>
            checkIdealMem q n gs
              (canonGlueDiff q n (d, j, t', ei, ri, rj) (qi, qj, ui.getD t' [], ui.getD j [],
                psi.getD a [], psj.getD a []))
              (psWits.getD a (0, [])))))))

/-- Explicit computable `HeightCode` for standard chart `i` from a `CanonCert`. -/
def certHeightCodeAt (n : ℕ) (c : CanonCert) (i : ℕ) : HeightCode :=
  let d := c.1.1
  let charts := c.2.1
  let opens := (charts.getD i ((0, []), [])).2
  let pos := opens.map fun oc => (0, [], [oc.1.1], oc.2.2.2.1)
  let neg := [(0, [], [polyOne], (homogMonomials n d).map (polyDehomogenize i))]
  (pos, neg)

/-! ## 7. Computability witnesses via `OAI`'s `eff` tactic -/

section Computability

set_option synthInstance.maxSize 4096

private theorem eff_of_computable₂ {α β γ : Type}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    [ERep α] [ERep β] [ERep γ]
    [StandardCode α] [StandardCode β] [StandardCode γ]
    {f : α → β → γ} (hf : Computable₂ f) : Eff f := by
  have hc : Eff (fun p : α × β => f p.1 p.2) := eff_iff_computable.mpr hf
  eff_intro a b
  eff_apply hc (a, b)
  eff

@[local effect] theorem eff_polyOne' : Eff polyOne := by unfold polyOne; eff
@[local effect] theorem eff_coeffNeg' : Eff coeffNeg := eff_iff_computable.mpr computable_coeffNeg
@[local effect] theorem eff_polyNeg' : Eff polyNeg := by unfold polyNeg; eff
@[local effect] theorem eff_coeffIsZero' : Eff coeffIsZero :=
  eff_iff_computable.mpr computable_coeffIsZero
@[local effect] theorem eff_polyPartialDeriv' : Eff polyPartialDeriv :=
  eff_of_computable₂ computable_polyPartialDeriv
@[local effect] theorem eff_polyDehomogenize' : Eff polyDehomogenize :=
  eff_of_computable₂ computable_polyDehomogenize
@[local effect] theorem eff_homogMonomials' : Eff homogMonomials :=
  eff_of_computable₂ computable_homogMonomials

@[local effect] theorem eff_polySub' : Eff polySub := by
  have hc : Eff (fun x : (Coeff × ℕ) × (Poly × Poly) => polySub x.1.1 x.1.2 x.2.1 x.2.2) :=
    eff_iff_computable.mpr computable_polySub
  eff_intro q n p₁ p₂
  eff_apply hc ((q, n), (p₁, p₂))
  eff

@[local effect] theorem eff_polyAdd' : Eff polyAdd := by
  have hc : Eff (fun x : (Coeff × ℕ) × (Poly × Poly) => polyAdd x.1.1 x.1.2 x.2.1 x.2.2) :=
    eff_iff_computable.mpr computable_polyAdd
  eff_intro q n p₁ p₂
  eff_apply hc ((q, n), (p₁, p₂))
  eff

@[local effect] theorem eff_polyMul' : Eff polyMul := by
  have hc : Eff (fun x : (Coeff × ℕ) × (Poly × Poly) => polyMul x.1.1 x.1.2 x.2.1 x.2.2) :=
    eff_iff_computable.mpr computable_polyMul
  eff_intro q n p₁ p₂
  eff_apply hc ((q, n), (p₁, p₂))
  eff

@[local effect] theorem can_list_getD {α : Type} [ERep α] :
    Eff (List.getD (α := α)) := by
  eff_list_induction x xs ih
  · eff_intro i d; simp [List.getD_eq_getElem?_getD]; eff
  · eff_intro i d
    eff_destruct! i with [] [k]
    · simp [List.getD_eq_getElem?_getD]; eff
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [← List.getD_eq_getElem?_getD]
      eff

@[local effect] theorem can_list_all {α : Type} [ERep α] :
    Eff (List.all (α := α)) := by
  eff_list_induction x xs ih
  · eff_intro p; rw [List.all_nil]; eff
  · eff_intro p; rw [List.all_cons]; eff

@[local effect] theorem can_list_range : Eff List.range := by
  eff_apply can_nat_induction (fun n => getE (List.range n))
  · rw [List.range_zero]; eff
  · eff_intro n ih; rw [List.range_succ]; eff

@[local effect] theorem can_list_zip {α β : Type} [ERep α] [ERep β] :
    Eff (List.zip (α := α) (β := β)) := by
  eff_list_induction x xs ih
  · eff_intro ys; rw [List.zip_nil_left]; eff
  · eff_intro ys
    eff_destruct! ys with [] [y ys']
    · rw [List.zip_nil_right]; eff
    · rw [List.zip_cons_cons]; eff

@[local effect] theorem can_list_zipIdx {α : Type} [ERep α] :
    Eff (fun (xs : List α) (k : ℕ) => List.zipIdx xs k) := by
  eff_list_induction x xs ih
  · eff_intro k; rw [List.zipIdx_nil]; eff
  · eff_intro k; rw [List.zipIdx_cons]; eff

@[local effect] theorem eff_polyEq : Eff polyEq := by
  eff_intro q n p₁ p₂; unfold polyEq; eff

@[local effect] theorem eff_polyMaxDeg : Eff polyMaxDeg := by
  eff_list_induction t ts ih
  · unfold polyMaxDeg; eff
  · eff_destruct! t with [m c]; rw [polyMaxDeg]; eff

@[local effect] theorem eff_sortMon' : Eff sortMon := by
  have hins : Eff insertNat := by
    eff_intro a
    eff_list_induction y ys ih
    · unfold insertNat; eff
    · rw [insertNat]; eff_cases h : a ≤ y
      · eff
      · rw [ite_eq_left h]; eff
      · rw [ite_eq_right h]; eff
  eff_list_induction x xs ih
  · unfold sortMon; eff
  · rw [sortMon]; eff

@[local effect] theorem eff_nat_replicate {α : Type} [ERep α] :
    Eff (List.replicate (α := α)) := by
  eff_apply can_nat_induction (fun k => getE (fun a : α => List.replicate k a))
  · eff_intro a; rw [List.replicate_zero]; eff
  · eff_intro k ih a; rw [List.replicate_succ]; eff

@[local effect] theorem eff_polyHomogAt : Eff polyHomogAt := by
  eff_intro i D
  eff_list_induction t ts ih
  · unfold polyHomogAt; eff
  · eff_destruct! t with [m c]
    unfold polyHomogAt
    rw [List.map_cons]
    eff

@[local effect] theorem eff_polyVar : Eff polyVar := by unfold polyVar; eff

@[local effect] theorem eff_polyVarPow : Eff polyVarPow := by
  eff_intro i k; unfold polyVarPow; eff

@[local effect] theorem eff_chartGens : Eff chartGens := by
  eff_intro q n i Fs; unfold chartGens; eff

@[local effect] theorem eff_polyDot : Eff polyDot := by
  eff_intro q n ps gs
  unfold polyDot
  eff_apply can_list_foldl <;> eff

@[local effect] theorem eff_polyPow : Eff polyPow := by
  eff_intro q n p
  eff_apply can_nat_induction (fun k => getE (polyPow q n p k))
  · rw [polyPow]; eff
  · eff_intro k ih; rw [polyPow]; eff

@[local effect] theorem eff_univarToPoly : Eff univarToPoly := by
  eff_intro k g; unfold univarToPoly; eff

@[local effect] theorem eff_checkIdealMem : Eff checkIdealMem := by
  eff_intro q n gs f w; unfold checkIdealMem; eff

@[local effect] theorem eff_checkLinIdealMem : Eff checkLinIdealMem := by
  eff_intro q n gs f w; unfold checkLinIdealMem; eff

@[local effect] theorem eff_checkDiffRel : Eff checkDiffRel := by
  eff_intro q n Fs gs w; unfold checkDiffRel; eff

@[local effect] theorem eff_canonGlueDiff : Eff canonGlueDiff := by
  eff_intro q n idx ps
  unfold canonGlueDiff
  eff

@[local effect] theorem eff_checkOpenCert : Eff checkOpenCert := by
  eff_intro qn dmi Fs oc
  unfold checkOpenCert
  eff

@[local effect] theorem eff_checkCanonCert : Eff checkCanonCert := by
  eff_intro q n Fs c
  unfold checkCanonCert
  eff

public theorem computable_polyEq :
    Computable (fun x : (Coeff × ℕ) × (Poly × Poly) => polyEq x.1.1 x.1.2 x.2.1 x.2.2) :=
  eff_iff_computable.mp (by eff)

public theorem computable_checkIdealMem :
    Computable (fun x : (Coeff × ℕ) × (List Poly × Poly × IdealWit) =>
      checkIdealMem x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  eff_iff_computable.mp (by eff)

public theorem computable_checkLinIdealMem :
    Computable (fun x : (Coeff × ℕ) × (List Poly × Poly × LinIdealWit) =>
      checkLinIdealMem x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  eff_iff_computable.mp (by eff)

public theorem computable_checkCanonCert :
    Computable (fun x : (Coeff × ℕ) × (List Poly × CanonCert) =>
      checkCanonCert x.1.1 x.1.2 x.2.1 x.2.2) :=
  eff_iff_computable.mp (by eff)

public theorem computable_certHeightCodeAt :
    Computable (fun x : ℕ × CanonCert × ℕ => certHeightCodeAt x.1 x.2.1 x.2.2) := by
  have hc : Eff certHeightCodeAt := by
    eff_intro n c i
    unfold certHeightCodeAt
    eff
  exact eff_iff_computable.mp (by eff)

end Computability

end JSP1049
