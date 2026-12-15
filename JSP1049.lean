import JSP1049.RootBox

/-!
# Algorithmic Effective Mordell Conjecture (`JSP-001049`)

Oracle-free `Partrec` algorithm `alg : CurveInput →. List (List Coeff) × ℕ` for curves of genus ≥ 2
over a number field `K` and finite extensions `L / K`:
- `JSP1049.partrec_alg`: `alg` is partial recursive (`Partrec`).
- `JSP1049.algorithmic_mordell`: on every valid `CurveInput` encoding a smooth proper
  geometrically integral curve of genus ≥ 2 over `K` and finite extension `L / K`, `alg`
  terminates and returns `(pts, B)` where `pts` is the exact, complete, projectively
  deduplicated finite set `X(L)` and `B : ℕ` bounds `projectiveHeight` of all points in `X(L)`.
- `JSP1049.algorithmic_mordell_coverage`: every such `(K, L, X, π, emb)` admits a valid
  oracle-free `CurveInput` encoding.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace JSP1049

set_option synthInstance.maxSize 4096

/-- Oracle-free `Partrec` Mordell solver:
given `(((q_K, emb_KL), q_L), (n, Fs_K))`, searches for a canonical-bundle certificate `cert`,
invokes the effective Vojta cut solver `findVojtaCut`, searches for a Nullstellensatz
univariate elimination certificate `ec`, and enumerates all `L`-rational points `pts` together
with a projective height bound `B : ℕ`. -/
def alg : CurveInput →. List (List Coeff) × ℕ := fun inp =>
  (findCanonCert (inp.1.1.1, inp.2.1, inp.2.2)).bind fun cert =>
    (findVojtaCut (inp, cert)).bind fun cut =>
      (findElimCert (inp.1.1.1, inp.2.1, inp.2.2, cut)).map fun ec =>
        let pts := enumeratePoints inp cert ec
        (pts, maxPointHeightBound inp.1.2 pts)

private def canonKey (inp : CurveInput) : Coeff × ℕ × List Poly :=
  (inp.1.1.1, inp.2.1, inp.2.2)

private def elimKey (p : (CurveInput × CanonCert) × Cut) : Coeff × ℕ × List Poly × Cut :=
  (p.1.1.1.1.1, p.1.1.2.1, p.1.1.2.2, p.2)

private def postEnum (p : ((CurveInput × CanonCert) × Cut) × ElimCert) : List (List Coeff) × ℕ :=
  let pts := enumeratePoints p.1.1.1 p.1.1.2 p.2
  (pts, maxPointHeightBound p.1.1.1.1.2 pts)

section AlgComputability

@[local effect] private theorem eff_enumeratePoints_top :
    Effective.Eff enumeratePoints := by
  have h : Effective.Eff (fun x : CurveInput × CanonCert × ElimCert =>
      enumeratePoints x.1 x.2.1 x.2.2) :=
    eff_iff_computable.mpr computable_enumeratePoints
  eff_intro inp cert ec
  change Effective.Runs _ _ (Effective.getE
    ((fun x : CurveInput × CanonCert × ElimCert =>
      enumeratePoints x.1 x.2.1 x.2.2) (inp, cert, ec)))
  eff

@[local effect] private theorem eff_maxPointHeightBound_top :
    Effective.Eff maxPointHeightBound := by
  have h : Effective.Eff (Function.uncurry maxPointHeightBound) :=
    eff_iff_computable.mpr computable_maxPointHeightBound
  eff_intro q_L pts
  change Effective.Runs _ _ (Effective.getE
    ((Function.uncurry maxPointHeightBound) (q_L, pts)))
  eff

private theorem computable_canonKey : Computable canonKey := by
  refine eff_iff_computable.mp ?_
  eff_intro inp
  unfold canonKey
  eff

private theorem computable_elimKey : Computable elimKey := by
  refine eff_iff_computable.mp ?_
  eff_intro p
  unfold elimKey
  eff

private theorem computable_postEnum : Computable postEnum := by
  refine eff_iff_computable.mp ?_
  eff_intro p
  unfold postEnum
  eff

end AlgComputability

/-- `alg` is partial recursive (`Partrec`). -/
theorem partrec_alg : Partrec alg := by
  unfold alg
  refine Partrec.bind (partrec_findCanonCert.comp computable_canonKey) ?_
  refine Partrec.bind partrec_findVojtaCut ?_
  exact Partrec.map (partrec_findElimCert.comp computable_elimKey) computable_postEnum

/-- Main theorem (`JSP-001049`):
On any oracle-free `CurveInput` encoding a smooth proper geometrically integral curve `X / K`
of genus ≥ 2 (`2 ≤ h⁰(ω_X)`) and a finite extension `L / K`, `alg inp` terminates and returns
`(pts, B)` such that `pts` is sound, complete, pairwise distinct modulo `Lˣ`-scaling, and `B`
bounds the projective height of every `L`-rational point on `X`. -/
theorem algorithmic_mordell
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π] [GeometricallyIntegral π]
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π)
    (hdim_sec : 2 ≤ OAI.NumberTheory.Vojta.dimensionOfSections π
      (FixedRank.logCanonicalBundle π (emptyDivisor X)))
    (hkrull : topologicalKrullDim X = 1)
    {inp : CurveInput} {α : K} {β : L}
    (henc : inp.Encodes π hsm emb α β) :
    ∃ out ∈ alg inp,
      let pts := out.1
      let B := out.2
      (∀ pt ∈ pts, pt.length = emb.n ∧ (∃ c ∈ pt, Coeff.eval c β ≠ 0) ∧
        ∃ y : X.pt L, π.pt y = Sp.pt (algebraMap K L) ∧
          emb.Rep y (fun k => Coeff.eval (pt.getD k.val []) β)) ∧
      (∀ y : X.pt L, π.pt y = Sp.pt (algebraMap K L) →
        ∃ pt ∈ pts, emb.Rep y (fun k => Coeff.eval (pt.getD k.val []) β)) ∧
      pts.Pairwise (fun u v => polyScaledEq inp.1.2 u v = false) ∧
      (∀ (y : X.pt L) (w : Fin emb.n → L),
        π.pt y = Sp.pt (algebraMap K L) → emb.Rep y w →
          projectiveHeight w ≤ (B : ℝ)) := by
  have : Smooth π := hsm.smooth
  have hdim_canon : 2 ≤ OAI.NumberTheory.Vojta.dimensionOfSections π
      (OAI.NumberTheory.Vojta.Geometry.Bridge.sheaf
        (OAI.NumberTheory.Vojta.Geometry.canonical π)) := by
    obtain ⟨e⟩ := canonical_represents_logCanonical π
    let := globals π (FixedRank.logCanonicalBundle π (emptyDivisor X))
    let := globals π (Geometry.Bridge.sheaf (Geometry.canonical π))
    let f : Γ(FixedRank.logCanonicalBundle π (emptyDivisor X), ⊤) ≃ₗ[K]
        Γ(Geometry.Bridge.sheaf (Geometry.canonical π), ⊤) :=
      { toFun := fun s => (e.hom.val.app (Opposite.op (⊤ : X.Opens))) s
        invFun := fun s => (e.inv.val.app (Opposite.op (⊤ : X.Opens))) s
        left_inv := fun s => by
          change ((e.hom ≫ e.inv).val.app (Opposite.op (⊤ : X.Opens))) s = s
          rw [e.hom_inv_id]
          rfl
        right_inv := fun s => by
          change ((e.inv ≫ e.hom).val.app (Opposite.op (⊤ : X.Opens))) s = s
          rw [e.inv_hom_id]
          rfl
        map_add' := fun s t => map_add _ s t
        map_smul' := fun c s => by
          let r : Γ(X, ⊤) := (π.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom) c
          exact (e.hom.val.app (Opposite.op (⊤ : X.Opens))).hom.map_smul r s }
    simpa [dimensionOfSections, f.finrank_eq] using hdim_sec
  obtain ⟨cert, hcert_mem, hcert_ok⟩ :=
    findCanonCert_terminates henc.hqK π hsm emb henc.hchart hdim_canon hkrull
  obtain ⟨cut, hcut_mem, Z, hZ_cuts, hZ_closed, hZ_ne, hcut_sound⟩ :=
    vojtaCut_terminates_and_sound π hsm emb henc hdim_sec hkrull hcert_ok
  obtain ⟨ec, hec_mem, hec_ok⟩ :=
    findElimCert_terminates_and_sound henc.hqK π hkrull emb henc.hchart cut hZ_cuts hZ_closed hZ_ne
  let pts := enumeratePoints inp cert ec
  let B := maxPointHeightBound inp.1.2 pts
  have hout : (pts, B) ∈ alg inp := by
    unfold alg
    rw [Part.mem_bind_iff]
    refine ⟨cert, hcert_mem, ?_⟩
    rw [Part.mem_bind_iff]
    refine ⟨cut, hcut_mem, ?_⟩
    rw [Part.mem_map_iff]
    exact ⟨ec, hec_mem, rfl⟩
  refine ⟨(pts, B), hout, ?_, ?_, ?_, ?_⟩
  · intro pt hpt
    exact enumeratePoints_sound π hsm emb henc cert ec hpt
  · intro y hπ
    exact enumeratePoints_complete π hsm emb henc hcert_ok hcut_sound hZ_cuts hec_ok y hπ
  · exact enumeratePoints_pairwise henc.hqL cert ec
  · intro y w hπ hw
    obtain ⟨pt, hpt_mem, hv_rep⟩ :=
      enumeratePoints_complete π hsm emb henc hcert_ok hcut_sound hZ_cuts hec_ok y hπ
    have hpt_sound := enumeratePoints_sound π hsm emb henc cert ec hpt_mem
    have hB_v := projectiveHeight_le_maxPointHeightBound henc.hqL (n := emb.n) hpt_mem hpt_sound.2.1
    have h_eq : ∃ s : Lˣ, w = s • (fun k : Fin emb.n => Coeff.eval (pt.getD k.val []) β) := by
      obtain ⟨s, hs⟩ := (hv_rep.eq_iff hw).mp rfl
      refine ⟨s, funext fun k => ?_⟩
      have hjk := congrFun hs (emb.index k)
      simpa [Function.comp_apply, Equiv.symm_apply_apply] using hjk.symm
    rcases h_eq with ⟨s, rfl⟩
    have hmul : projectiveHeight (fun k : Fin emb.n => (s : L) * Coeff.eval (pt.getD k.val []) β) =
        projectiveHeight (fun k : Fin emb.n => Coeff.eval (pt.getD k.val []) β) :=
      projectiveHeight_mul (Set.finite_range _) s.ne_zero
    have h_eq' : (fun k : Fin emb.n => (s : L) * Coeff.eval (pt.getD k.val []) β) =
        s • (fun k : Fin emb.n => Coeff.eval (pt.getD k.val []) β) := by
      funext k; simp [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [← h_eq']
    dsimp only [B, pts]
    exact hmul.trans_le hB_v

private noncomputable def monVal' {K : Type} [Field K] (n : ℕ) (m : List ℕ) : MvPolynomial (Fin n) K :=
  (m.map fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0).prod

private theorem polyVal_nil' {K : Type} [Field K] (α : K) (n : ℕ) :
    Poly.val ([] : Poly) α n = 0 := rfl

private theorem polyVal_cons' {K : Type} [Field K] (α : K) (n : ℕ) (z : List ℕ × Coeff) (p : Poly) :
    Poly.val (z :: p) α n = MvPolynomial.C (Coeff.eval z.2 α) * monVal' n z.1 + Poly.val p α n := rfl

private theorem monVal'_cons {K : Type} [Field K] (n i : ℕ) (m : List ℕ) :
    monVal' (K := K) n (i :: m) =
      (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0) * monVal' n m := by
  simp [monVal']

private theorem monVal'_append {K : Type} [Field K] (n : ℕ) (m₁ m₂ : List ℕ) :
    monVal' (K := K) n (m₁ ++ m₂) = monVal' n m₁ * monVal' n m₂ := by
  simp [monVal', List.map_append, List.prod_append]

private theorem sortMon_perm_local (m : List ℕ) : (sortMon m).Perm m := by
  have hins : ∀ (a : ℕ) (xs : List ℕ), (insertNat a xs).Perm (a :: xs) := by
    intro a xs
    induction xs with
    | nil => simp [insertNat]
    | cons y ys ih =>
      simp only [insertNat]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.cons y ih).trans (List.Perm.swap a y ys)
  induction m with
  | nil => simp [sortMon]
  | cons x xs ih => exact (hins x (sortMon xs)).trans (List.Perm.cons x ih)

private theorem monVal'_perm {K : Type} [Field K] (n : ℕ) {m₁ m₂ : List ℕ} (h : m₁.Perm m₂) :
    monVal' (K := K) n m₁ = monVal' n m₂ :=
  (h.map _).prod_eq

private theorem polyHomogAt_isHomogeneous {K : Type} [Field K] [CharZero K]
    (α : K) {n i D : ℕ} (hi : i < n) (p : Poly)
    (hp : ∀ z ∈ p, z.1.length ≤ D ∧ ∀ a ∈ z.1, a < n) :
    ((polyHomogAt i D p).val α n).IsHomogeneous D := by
  induction p with
  | nil => simp [polyHomogAt, polyVal_nil', MvPolynomial.isHomogeneous_zero]
  | cons z zs ih =>
    rw [polyHomogAt, List.map_cons, polyVal_cons']
    refine MvPolynomial.IsHomogeneous.add ?_ (ih fun w hw => hp w (by simp [hw]))
    obtain ⟨hzd, hza⟩ := hp z (by simp)
    have hmon_hom : ∀ (m : List ℕ), (∀ a ∈ m, a < n) →
        (monVal' (K := K) n m).IsHomogeneous m.length := by
      intro m hm
      induction m with
      | nil =>
        rw [List.length_nil]
        change (1 : MvPolynomial (Fin n) K).IsHomogeneous 0
        exact MvPolynomial.isHomogeneous_one _ _
      | cons a as iha =>
        simp only [monVal', List.map_cons, List.prod_cons, List.length_cons]
        have ha : a < n := hm a (by simp)
        rw [dite_eq_left ha]
        have hmul := (MvPolynomial.isHomogeneous_X K ⟨a, ha⟩).mul
          (iha fun b hb => hm b (by simp [hb]))
        rwa [add_comm 1 as.length] at hmul
    have hm_all : ∀ a ∈ z.1 ++ List.replicate (D - z.1.length) i, a < n := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hza a ha
      · rw [List.eq_of_mem_replicate ha]; exact hi
    have hlen : (z.1 ++ List.replicate (D - z.1.length) i).length = D := by
      simp [List.length_append, List.length_replicate]; omega
    have h1 := (hmon_hom _ hm_all).C_mul (Coeff.eval z.2 α)
    rw [hlen] at h1
    change (MvPolynomial.C (Coeff.eval z.2 α) *
      monVal' n (sortMon (z.1 ++ List.replicate (D - z.1.length) i))).IsHomogeneous D
    rw [monVal'_perm n (sortMon_perm_local _)]
    exact h1

private theorem monVal'_eq_zero_of_not_lt {K : Type} [Field K] (n : ℕ) {m : List ℕ}
    {a : ℕ} (ha : a ∈ m) (hn : ¬ a < n) :
    monVal' (K := K) n m = 0 := by
  induction m with
  | nil => cases ha
  | cons b bs ih =>
    rw [monVal'_cons]
    rcases List.mem_cons.mp ha with rfl | hbs
    · rw [dite_eq_right hn, zero_mul]
    · rw [ih hbs, mul_zero]

private theorem poly_filter_lt_val {K : Type} [Field K] [CharZero K] (α : K) (n : ℕ) (p : Poly) :
    Poly.val (p.filter fun z => z.1.all (· < n)) α n = Poly.val p α n := by
  induction p with
  | nil => simp [polyVal_nil']
  | cons z zs ih =>
    rw [List.filter_cons]
    split_ifs with hz
    · rw [polyVal_cons', polyVal_cons', ih]
    · rw [polyVal_cons', ih]
      have hnot : ¬ ∀ a ∈ z.1, a < n := by
        intro h
        exact hz (List.all_eq_true.mpr fun a ha => decide_eq_true (h a ha))
      push Not at hnot
      obtain ⟨a, ha, hna⟩ := hnot
      rw [monVal'_eq_zero_of_not_lt n ha (not_lt.mpr hna), mul_zero, zero_add]

private theorem dehomogenize_sub_mod {K : Type} [Field K] [CharZero K]
    (α : K) {n i : ℕ} (hi : i < n) (p : Poly) :
    ((polyDehomogenize i p).val α n) - (p.val α n) ∈
      Ideal.span ({MvPolynomial.X ⟨i, hi⟩ - 1} : Set (MvPolynomial (Fin n) K)) := by
  let I := Ideal.span ({MvPolynomial.X ⟨i, hi⟩ - 1} : Set (MvPolynomial (Fin n) K))
  have hmod : Ideal.Quotient.mk I ((polyDehomogenize i p).val α n) =
      Ideal.Quotient.mk I (p.val α n) := by
    rw [polyDehomogenize_val hi]
    have hcomp : ((Ideal.Quotient.mk I).comp
        (MvPolynomial.aeval (fun j : Fin n =>
          if j.val = i then (1 : MvPolynomial (Fin n) K) else MvPolynomial.X j)).toRingHom) =
        Ideal.Quotient.mk I := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro j
        change (Ideal.Quotient.mk I) ((MvPolynomial.aeval _) (MvPolynomial.X j)) =
          (Ideal.Quotient.mk I) (MvPolynomial.X j)
        rw [MvPolynomial.aeval_X]
        split_ifs with hj
        · have hji : j = ⟨i, hi⟩ := Fin.ext hj
          rw [map_one, hji]
          symm
          rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
        · rfl
    exact congrArg (fun f : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K ⧸ I => f (p.val α n)) hcomp
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact hmod

private theorem eval_homog_of_rep_eq {K R : Type} [Field K] [CommRing R]
    (f : K →+* R) {n d : ℕ} {p : MvPolynomial (Fin n) K} (hp : p.IsHomogeneous d)
    {u v : Fin n → R} (s : Rˣ) (huv : ∀ k, v k = (s : R) * u k)
    (hu0 : MvPolynomial.eval₂ f u p = 0) :
    MvPolynomial.eval₂ f v p = 0 := by
  have hfun : v = fun k => (s : R) * u k := funext huv
  have hmul : MvPolynomial.eval₂ f v p = (s : R) ^ d * MvPolynomial.eval₂ f u p := by
    rw [hfun, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hdeg : ∑ i : Fin n, m i = d := by
      have h := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, smul_eq_mul, mul_one, Finsupp.sum_fintype] using h
    have hprod : ∏ i : Fin n, ((s : R) * u i) ^ m i =
        (s : R) ^ d * ∏ i : Fin n, u i ^ m i := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]
    ring
  rw [hmul, hu0, mul_zero]

private theorem exists_coeff_of_poly (p : Polynomial ℚ) : ∃ c : Coeff, Coeff.val c = p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨cp, hcp⟩ := ihp; obtain ⟨cq, hcq⟩ := ihq
    exact ⟨coeffAdd cp cq, by rw [coeffAdd_val, hcp, hcq]⟩
  | monomial n a =>
    refine ⟨coeffShift n [(a.num, a.den)], ?_⟩
    rw [coeffShift_val, Coeff.val_cons, Coeff.val_nil, mul_zero, add_zero,
      RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, Rat.num_div_den,
      mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

/-- Coverage theorem: every smooth proper integral curve `X / K` with a projective embedding
and any finite extension `L / K` admits an oracle-free `CurveInput` encoding. -/
theorem algorithmic_mordell_coverage
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π]
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π) :
    ∃ (inp : CurveInput) (α : K) (β : L), inp.Encodes π hsm emb α β := by
  -- 1. Primitive elements for `K / ℚ` and `L / ℚ`
  obtain ⟨α, hα_adjoin⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨β, hβ_adjoin⟩ := Field.exists_primitive_element ℚ L
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hβ_int : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  obtain ⟨q_K, hqK_val⟩ := exists_coeff_of_poly (minpoly ℚ α)
  obtain ⟨q_L, hqL_val⟩ := exists_coeff_of_poly (minpoly ℚ β)
  have hqK : q_K.Represents α := ⟨hqK_val, hα_adjoin⟩
  have hqL : q_L.Represents β := ⟨hqL_val, hβ_adjoin⟩
  -- 2. Express `algebraMap K L α` as a polynomial in `β` over `ℚ`
  obtain ⟨emb_KL, hembKL⟩ := hqL.eval_surjective (algebraMap K L α)
  -- 3. Homogeneous defining equations `Fs` for `X ↪ P(emb.n)`
  have hchart_gens : ∀ i : Fin emb.n, ∃ Fs_i : List Poly,
      (∀ F ∈ Fs_i, ∃ d, (F.val α emb.n).IsHomogeneous d) ∧
      (∀ F ∈ Fs_i, ∀ j : Fin emb.n,
        (polyDehomogenize j.val F).val α (emb.patch j).n ∈ RingHom.ker (emb.patch j).substitution) ∧
      (RingHom.ker (emb.patch i).substitution ≤
        Ideal.span ((fun g : Poly => g.val α (emb.patch i).n) ''
          {g | g ∈ chartGens q_K emb.n i.val Fs_i})) := by
    intro i
    by_cases hU : ((emb.patch i).U : Set X).Nonempty
    · have hfg : (RingHom.ker (emb.patch i).substitution).FG :=
        IsNoetherian.noetherian _
      obtain ⟨S_i, hS_i⟩ := hfg
      have hP : ∀ p : S_i, ∃ P : Poly, P.val α emb.n = p.1 ∧
          ∀ z ∈ P, ∀ a ∈ z.1, a < emb.n := fun p => by
        obtain ⟨P₀, hP₀⟩ := exists_poly_val_eq hqK emb.n p.1
        refine ⟨P₀.filter (fun z => z.1.all (· < emb.n)), ?_, ?_⟩
        · rw [poly_filter_lt_val, hP₀]
        · intro z hz a ha
          exact of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hz).2 a ha)
      choose P hP_val hP_lt using hP
      let Fs_i : List Poly := S_i.attach.toList.map fun p =>
        polyHomogAt i.val (polyMaxDeg (P p)) (P p)
      have hFs_hom : ∀ F ∈ Fs_i, ∃ d, (F.val α emb.n).IsHomogeneous d := by
        intro F hF
        rcases List.mem_map.mp hF with ⟨p, _, rfl⟩
        exact ⟨polyMaxDeg (P p), polyHomogAt_isHomogeneous α i.isLt (P p) fun z hz =>
          ⟨polyMaxDeg_ge hz, hP_lt p z hz⟩⟩
      refine ⟨Fs_i, hFs_hom, ?_, ?_⟩
      · intro F hF j
        by_cases hUj : ((emb.patch j).U : Set X).Nonempty
        · have hgen_i : genericPoint X ∈ (emb.patch i).U := by
            obtain ⟨y, hy⟩ := hU
            have hcl : y ∈ closure ({genericPoint X} : Set X) :=
              (genericPoint_spec X).symm ▸ Set.mem_univ y
            obtain ⟨z, hzU, hz_eq⟩ := mem_closure_iff.mp hcl _ (emb.patch i).U.isOpen hy
            exact hz_eq ▸ hzU
          have hgen_j : genericPoint X ∈ (emb.patch j).U := by
            obtain ⟨y, hy⟩ := hUj
            have hcl : y ∈ closure ({genericPoint X} : Set X) :=
              (genericPoint_spec X).symm ▸ Set.mem_univ y
            obtain ⟨z, hzU, hz_eq⟩ := mem_closure_iff.mp hcl _ (emb.patch j).U.isOpen hy
            exact hz_eq ▸ hzU
          let x_fn := X.ptFn
          have hx_supp : x_fn.support = genericPoint X := X.support_ptFn
          have hx_i : x_fn.support ∈ (emb.patch i).U := hx_supp.symm ▸ hgen_i
          have hx_j : x_fn.support ∈ (emb.patch j).U := hx_supp.symm ▸ hgen_j
          rcases List.mem_map.mp hF with ⟨p, _, rfl⟩
          have hp_ker : (P p).val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
            change (P p).val α emb.n ∈ _
            rw [hP_val p, ← hS_i]
            exact Ideal.subset_span p.2
          have hp_ev0 : MvPolynomial.eval₂ (π.pt x_fn).toRingHom ((emb.patch i).ev x_fn)
              ((P p).val α emb.n) = 0 := by
            have hev := (emb.patch i).chart.eval_ev x_fn ((P p).val α (emb.patch i).n)
            rw [x_fn.eval_def, ← (emb.patch i).corr_substitution _ x_fn.support hx_i,
              RingHom.mem_ker.mp hp_ker, map_zero, map_zero] at hev
            exact hev.symm
          let ev_i : Fin emb.n → X.Fn := (emb.patch i).ev x_fn
          let ev_j : Fin emb.n → X.Fn := (emb.patch j).ev x_fn
          have hF_ev0 : MvPolynomial.eval₂ (π.pt x_fn).toRingHom ev_i
              ((polyHomogAt i.val (polyMaxDeg (P p)) (P p)).val α emb.n) = 0 := by
            have hhe := polyHomogAt_eval₂ (π.pt x_fn).toRingHom α i.isLt (P p) le_rfl
              ev_i ev_i (fun k => by change (emb.patch i).ev x_fn k = (emb.patch i).ev x_fn i * _; rw [emb.patch_ev_self hx_i, one_mul])
            change (MvPolynomial.eval₂Hom (π.pt x_fn).toRingHom ev_i) _ = 0
            rw [hhe, show ev_i ⟨i.val, i.isLt⟩ = 1 from emb.patch_ev_self hx_i, one_pow, one_mul]
            exact hp_ev0
          have hrep_i := emb.rep_patch hx_i
          have hrep_j := emb.rep_patch hx_j
          obtain ⟨s, hs⟩ := hrep_i.exists_unit_smul hrep_j
          obtain ⟨d, hd⟩ := hFs_hom _ hF
          have hF_evj : MvPolynomial.eval₂ (π.pt x_fn).toRingHom ev_j
              ((polyHomogAt i.val (polyMaxDeg (P p)) (P p)).val α emb.n) = 0 := by
            refine eval_homog_of_rep_eq (π.pt x_fn).toRingHom hd s (fun k => ?_) hF_ev0
            have hk := congrFun hs k
            change (s : X.Fn) * (emb.patch i).ev x_fn k = (emb.patch j).ev x_fn k at hk
            exact hk.symm
          have hdehom_ev0 : x_fn.eval ((emb.patch j).eval
              ((polyDehomogenize j.val (polyHomogAt i.val (polyMaxDeg (P p)) (P p))).val α (emb.patch j).n)) = 0 := by
            rw [(emb.patch j).chart.eval_ev x_fn _]
            have hcomp : ((MvPolynomial.eval₂Hom (π.pt x_fn).toRingHom ev_j).comp
                (MvPolynomial.aeval (fun k : Fin emb.n =>
                  if k.val = j.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X k)).toRingHom) =
                MvPolynomial.eval₂Hom (π.pt x_fn).toRingHom ev_j := by
              apply MvPolynomial.ringHom_ext
              · intro c
                change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.C c)) = _
                rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
              · intro k
                change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.X k)) = _
                rw [MvPolynomial.aeval_X]
                split_ifs with hk
                · have hkj : k = j := Fin.ext hk
                  rw [hkj, map_one, MvPolynomial.eval₂Hom_X']
                  exact (emb.patch_ev_self hx_j).symm
                · rfl
            change (MvPolynomial.eval₂Hom (π.pt x_fn).toRingHom ev_j) _ = 0
            rw [show (polyDehomogenize j.val _).val α (emb.patch j).n =
                (polyDehomogenize j.val _).val α emb.n from rfl, polyDehomogenize_val j.isLt]
            have hcomp_app := congrArg
              (fun f : MvPolynomial (Fin emb.n) K →+* X.Fn =>
                f ((polyHomogAt i.val (polyMaxDeg (P p)) (P p)).val α emb.n)) hcomp
            exact hcomp_app.trans hF_evj
          rw [RingHom.mem_ker]
          apply AlgebraicGeometry.germ_injective_of_isIntegral X (genericPoint X) hgen_j
          rw [map_zero]
          change X.germOs (emb.patch j).U (genericPoint X) hgen_j
            ((emb.patch j).substitution ((polyDehomogenize j.val
              (polyHomogAt i.val (polyMaxDeg (P p)) (P p))).val α (emb.patch j).n)) = 0
          rw [(emb.patch j).corr_substitution _ (genericPoint X) hgen_j]
          exact (X.eval_ptFn _).symm.trans hdehom_ev0
        · have hUj_empty : (emb.patch j).U = ⊥ :=
            TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hUj ⟨x, hx⟩)
          rw [RingHom.mem_ker]
          have : Subsingleton Γ(X, (emb.patch j).U) := by rw [hUj_empty]; exact inferInstance
          exact Subsingleton.elim _ _
      · rw [← hS_i, Ideal.span_le]
        intro p hp
        let ps : S_i := ⟨p, hp⟩
        have hF_mem : polyHomogAt i.val (polyMaxDeg (P ps)) (P ps) ∈ Fs_i :=
          List.mem_map.mpr ⟨ps, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        have h_dehom_mem : polyDehomogenize i.val (polyHomogAt i.val (polyMaxDeg (P ps)) (P ps)) ∈
            chartGens q_K emb.n i.val Fs_i := by
          simp only [chartGens, List.mem_cons, List.mem_map]
          exact Or.inr ⟨_, hF_mem, rfl⟩
        have h_sub_mem : polySub q_K emb.n (polyVar i.val) polyOne ∈
            chartGens q_K emb.n i.val Fs_i := by
          simp [chartGens]
        let I : Ideal (MvPolynomial (Fin emb.n) K) :=
          Ideal.span ((fun g : Poly => g.val α emb.n) ''
            {g | g ∈ chartGens q_K emb.n i.val Fs_i})
        have hI_sub : MvPolynomial.X i - 1 ∈ I := by
          have hv : (polySub q_K emb.n (polyVar i.val) polyOne).val α emb.n =
              MvPolynomial.X i - 1 := by
            rw [polySub_val hqK emb.n (polyVar i.val) polyOne, polyVar_val α i.isLt, polyOne_val]
          rw [← hv]
          exact Ideal.subset_span ⟨_, h_sub_mem, rfl⟩
        have h_mod2 : (polyDehomogenize i.val (P ps)).val α emb.n - (P ps).val α emb.n ∈
            Ideal.span ({MvPolynomial.X i - 1} : Set (MvPolynomial (Fin emb.n) K)) :=
          dehomogenize_sub_mod α i.isLt _
        -- Even simpler: `polyDehomogenize i (polyHomogAt i D q) = polyDehomogenize i q` up to value!
        have h_eq_dehom : (polyDehomogenize i.val (polyHomogAt i.val (polyMaxDeg (P ps)) (P ps))).val α emb.n =
            (polyDehomogenize i.val (P ps)).val α emb.n := by
          rw [polyDehomogenize_val i.isLt, polyDehomogenize_val i.isLt]
          -- `aeval` sends `X i ↦ 1`, so `polyHomogAt i D q` has the same image as `q`!
          have h_aeval : ∀ (q : Poly),
              (MvPolynomial.aeval (fun j : Fin emb.n =>
                if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j))
                ((polyHomogAt i.val (polyMaxDeg (P ps)) q).val α emb.n) =
                (MvPolynomial.aeval (fun j : Fin emb.n =>
                  if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j))
                (q.val α emb.n) := by
            intro q
            let φ_a : MvPolynomial (Fin emb.n) K →ₐ[K] MvPolynomial (Fin emb.n) K :=
              MvPolynomial.aeval (fun j : Fin emb.n =>
                if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)
            have hrep_one : ∀ k : ℕ, φ_a (monVal' emb.n (List.replicate k i.val)) = 1 := by
              intro k
              induction k with
              | zero => simp [monVal']
              | succ k ihk =>
                rw [List.replicate_succ, monVal'_cons, dite_eq_left i.isLt, map_mul, ihk, mul_one]
                simp [φ_a]
            induction q with
            | nil => simp [polyHomogAt, polyVal_nil']
            | cons z zs ih =>
              rw [polyHomogAt, List.map_cons, polyVal_cons', polyVal_cons', map_add, map_add]
              change _ + (MvPolynomial.aeval fun j : Fin emb.n =>
                  if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)
                  ((polyHomogAt i.val (polyMaxDeg (P ps)) zs).val α emb.n) = _
              rw [ih]
              congr 1
              dsimp only
              rw [map_mul, map_mul, monVal'_perm emb.n (sortMon_perm_local _),
                monVal'_append, map_mul]
              have hrep : (MvPolynomial.aeval fun j : Fin emb.n =>
                  if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)
                  (monVal' emb.n (List.replicate (polyMaxDeg (P ps) - z.1.length) i.val)) = 1 :=
                hrep_one _
              rw [hrep, mul_one]
          exact h_aeval (P ps)
        have h_in_I : (polyDehomogenize i.val (P ps)).val α emb.n ∈ I := by
          rw [← h_eq_dehom]
          exact Ideal.subset_span ⟨_, h_dehom_mem, rfl⟩
        have h_le_I : Ideal.span ({MvPolynomial.X i - 1} : Set (MvPolynomial (Fin emb.n) K)) ≤ I :=
          Ideal.span_le.mpr fun q hq => by
            rw [Set.mem_singleton_iff] at hq
            subst hq
            exact hI_sub
        have h_diff_in_I := h_le_I h_mod2
        have hp_in_I : (P ps).val α emb.n ∈ I := by
          convert I.sub_mem h_in_I h_diff_in_I using 1
          ring
        rw [hP_val ps] at hp_in_I
        exact hp_in_I
    · refine ⟨[polyVar i.val], ?_, ?_, ?_⟩
      · intro F hF
        rcases List.mem_singleton.mp hF with rfl
        refine ⟨1, ?_⟩
        rw [polyVar_val α i.isLt]
        exact MvPolynomial.isHomogeneous_X K i
      · intro F hF j
        rcases List.mem_singleton.mp hF with rfl
        by_cases hUj : ((emb.patch j).U : Set X).Nonempty
        · have hgen_j : genericPoint X ∈ (emb.patch j).U := by
            obtain ⟨y, hy⟩ := hUj
            have hcl : y ∈ closure ({genericPoint X} : Set X) :=
              (genericPoint_spec X).symm ▸ Set.mem_univ y
            obtain ⟨z, hzU, hz_eq⟩ := mem_closure_iff.mp hcl _ (emb.patch j).U.isOpen hy
            exact hz_eq ▸ hzU
          let x_fn := X.ptFn
          have hx_supp : x_fn.support = genericPoint X := X.support_ptFn
          have hx_j : x_fn.support ∈ (emb.patch j).U := hx_supp.symm ▸ hgen_j
          have h_ev0 : (emb.patch j).ev x_fn i = 0 := by
            by_contra hnz
            have hx_i : x_fn.support ∈ (emb.patch i).U := by
              have hrep := emb.rep_patch hx_j
              let u := Units.mk0 ((emb.patch j).ev x_fn i)⁻¹ (inv_ne_zero hnz)
              exact (emb.patch_iff.mpr ⟨hrep.unit_smul u, by
                change ((emb.patch j).ev x_fn i)⁻¹ * (emb.patch j).ev x_fn i = 1
                exact inv_mul_cancel₀ hnz⟩).1
            exact hU ⟨x_fn.support, hx_i⟩
          have hdehom_ev0 : x_fn.eval ((emb.patch j).eval
              ((polyDehomogenize j.val (polyVar i.val)).val α (emb.patch j).n)) = 0 := by
            rw [(emb.patch j).chart.eval_ev x_fn _]
            change (MvPolynomial.eval₂Hom _ _) _ = 0
            rw [show (polyDehomogenize j.val (polyVar i.val)).val α (emb.patch j).n =
                (polyDehomogenize j.val (polyVar i.val)).val α emb.n from rfl,
              polyDehomogenize_val j.isLt, polyVar_val α i.isLt, MvPolynomial.aeval_X]
            split_ifs with hij
            · exfalso; exact hU (by convert hUj using 2; exact congrArg (fun k => (emb.patch k).U) (Fin.ext hij))
            · have hi_eq : (⟨i.val, i.isLt⟩ : Fin emb.n) = i := Fin.eta i i.isLt
              rw [hi_eq]
              erw [MvPolynomial.eval₂Hom_X']
              exact h_ev0
          rw [RingHom.mem_ker]
          apply AlgebraicGeometry.germ_injective_of_isIntegral X (genericPoint X) hgen_j
          rw [map_zero]
          change X.germOs (emb.patch j).U (genericPoint X) hgen_j
            ((emb.patch j).substitution ((polyDehomogenize j.val
              (polyVar i.val)).val α (emb.patch j).n)) = 0
          rw [(emb.patch j).corr_substitution _ (genericPoint X) hgen_j]
          exact (X.eval_ptFn _).symm.trans hdehom_ev0
        · have hUj_empty : (emb.patch j).U = ⊥ :=
            TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hUj ⟨x, hx⟩)
          rw [RingHom.mem_ker]
          have : Subsingleton Γ(X, (emb.patch j).U) := by rw [hUj_empty]; exact inferInstance
          exact Subsingleton.elim _ _
      · have h_one : polyDehomogenize i.val (polyVar i.val) ∈ chartGens q_K emb.n i.val [polyVar i.val] := by
          simp only [chartGens, List.mem_cons, List.mem_map]
          exact Or.inr ⟨polyVar i.val, by simp, rfl⟩
        intro p _
        rw [← mul_one p]
        apply Ideal.mul_mem_left _ p
        have h1 : (1 : MvPolynomial (Fin (emb.patch i).n) K) =
            (polyDehomogenize i.val (polyVar i.val)).val α (emb.patch i).n := by
          change 1 = (polyDehomogenize i.val (polyVar i.val)).val α emb.n
          rw [polyDehomogenize_val i.isLt, polyVar_val α i.isLt, MvPolynomial.aeval_X, ite_eq_left rfl]
        rw [h1]
        exact Ideal.subset_span ⟨_, h_one, rfl⟩
  choose Fs_i hFs_hom hFs_ker hFs_span using hchart_gens
  let Fs : List Poly := (List.finRange emb.n).flatMap Fs_i
  have hpos_n : 0 < emb.n := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨p, hp, _⟩ := emb.patches_cover x₀
    simp [ProjectiveEmbedding.patches] at hp
    obtain ⟨i, _, _⟩ := hp
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine ⟨(((q_K, emb_KL), q_L), (emb.n, Fs)), α, β, hqK, hembKL, hqL, ⟨rfl, hpos_n, ?_, ?_⟩⟩
  · intro F hF
    rcases List.mem_flatMap.mp hF with ⟨i, _, hFi⟩
    exact hFs_hom i F hFi
  · intro i
    apply le_antisymm
    · refine le_trans (hFs_span i) (Ideal.span_mono ?_)
      rintro _ ⟨g, hg, rfl⟩
      refine ⟨g, ?_, rfl⟩
      simp only [chartGens, List.mem_cons, List.mem_map] at hg ⊢
      rcases hg with rfl | ⟨F, hF, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨F, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hF⟩, rfl⟩
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨g, hg, rfl⟩
      change (emb.patch i).substitution (g.val α (emb.patch i).n) = 0
      simp only [chartGens, List.mem_cons, List.mem_map] at hg
      rcases hg with rfl | ⟨F, hF, rfl⟩
      · have hi : i.val < (emb.patch i).n := i.isLt
        change (emb.patch i).substitution
          ((polySub q_K (emb.patch i).n (polyVar i.val) polyOne).val α (emb.patch i).n) = 0
        rw [polySub_val hqK (emb.patch i).n (polyVar i.val) polyOne, polyVar_val α hi, polyOne_val,
          map_sub, map_one]
        have hi_eq : (⟨i.val, hi⟩ : Fin (emb.patch i).n) = i := Fin.eta i hi
        by_cases hUi : ((emb.patch i).U : Set X).Nonempty
        · have hgen_i : genericPoint X ∈ (emb.patch i).U := by
            obtain ⟨y, hy⟩ := hUi
            have hcl : y ∈ closure ({genericPoint X} : Set X) :=
              (genericPoint_spec X).symm ▸ Set.mem_univ y
            obtain ⟨z, hzU, hz_eq⟩ := mem_closure_iff.mp hcl _ (emb.patch i).U.isOpen hy
            exact hz_eq ▸ hzU
          apply AlgebraicGeometry.germ_injective_of_isIntegral X (genericPoint X) hgen_i
          rw [map_zero, map_sub, map_one, sub_eq_zero]
          change X.germOs (emb.patch i).U (genericPoint X) hgen_i
            ((emb.patch i).substitution (MvPolynomial.X ⟨i.val, hi⟩)) = 1
          rw [(emb.patch i).corr_substitution _ (genericPoint X) hgen_i]
          change X.atGen ((emb.patch i).eval (MvPolynomial.X ⟨i.val, hi⟩)) = (1 : X.Fn)
          rw [← X.eval_ptFn, (emb.patch i).chart.eval_ev X.ptFn _, MvPolynomial.eval₂_X, hi_eq]
          exact emb.patch_ev_self (X.support_ptFn.symm ▸ hgen_i)
        · have hUi_empty : (emb.patch i).U = ⊥ :=
            TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hUi ⟨x, hx⟩)
          have : Subsingleton Γ(X, (emb.patch i).U) := by rw [hUi_empty]; exact inferInstance
          exact Subsingleton.elim _ _
      · rcases List.mem_flatMap.mp hF with ⟨j, _, hFj⟩
        exact RingHom.mem_ker.mp (hFs_ker j F hFj i)

end JSP1049
