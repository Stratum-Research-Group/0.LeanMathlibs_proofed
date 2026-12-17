import Foliation.Compat.Algebra.RadicalOfPrincipalSpan
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem integralTaylorExponents_eq_top_of_closure_eq_top (hMU : LogCharts.TaylorPreservesMonomialDivisor k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {π : IdealSheaf k K} {R' : Subalgebra k K} (hpt' : IsPoint R')
    (C'' : LogCoordinates R' (π R')) (τ'' : K →ₐ[k] MvPowerSeries (Fin C''.r ⊕ Fin C''.c ⊕ Fin C''.d) K)
    (h0'' : ∀ f, constantCoeff (τ'' f) = f) (hT'' : IsLogTranslation C'' 1 τ'')
    (hk'' : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τ'' f)) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hQ : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ R' ∧ π R' ⊆ radical R' {LogCharts.laurentMonomial e a}) : integralTaylorExponents hSA τ'' h0'' R' e = ⊤ := by
  classical
  have hQle : Q ≤ (integralTaylorExponents hSA τ'' h0'' R' e).toAddSubmonoid := by
    intro a ha
    obtain ⟨hmR, hπm⟩ := hQ a ha
    obtain ⟨a₀, ha₀, -, hrad⟩ := C''.bdry
    have hg : LogCharts.laurentMonomial C''.e a₀ ∈ R' := laurentMonomial_mem_of_mem_cone C'' ha₀
    have hg0 : LogCharts.laurentMonomial C''.e a₀ ≠ 0 := laurentMonomial_ne_zero C''.e a₀
    have hown : a₀ ∈ integralTaylorExponents hSA τ'' h0'' R' C''.e := by
      rw [integralTaylorExponents_logCoord_eq_top hSA C'' τ'' h0'' hT'']; exact AddSubgroup.mem_top a₀
    have hgspan : HasCoeffsIn (spanIn R' {LogCharts.laurentMonomial C''.e a₀}) (τ'' (LogCharts.laurentMonomial C''.e a₀)) := hasCoeffsIn_spanIn_of_normalizedTaylorMonomial τ'' C''.e a₀ hown
    have hgrad : LogCharts.laurentMonomial C''.e a₀ ∈ radical R' {LogCharts.laurentMonomial e a} := by
      have hself : LogCharts.laurentMonomial C''.e a₀ ∈ radical R' {LogCharts.laurentMonomial C''.e a₀} :=
        ⟨hg, 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
      have hself' : LogCharts.laurentMonomial C''.e a₀ ∈ radical R' (π R') := by
        rw [show radical R' (π R') = radical R' {LogCharts.laurentMonomial C''.e a₀} from hrad]; exact hself
      obtain ⟨-, n, hn⟩ := hself'
      exact mem_radical_of_pow_mem hg n (spanIn_subset_radical_singleton hmR hπm hn)
    have key := hMU K R' hpt' τ'' (LogCharts.laurentMonomial C''.e a₀) (LogCharts.laurentMonomial e a) h0'' hk'' hg hg0 hgspan hmR
      (laurentMonomial_ne_zero e a) hgrad
    exact hasCoeffsIn_normalizedTaylorMonomial_of_spanIn τ'' e a key
  rw [eq_top_iff, ← hgen]
  rw [AddSubgroup.closure_le]
  exact hQle
theorem isUnitIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x : K} (hx : IsUnitIn R x) : IsUnitIn R' x := by
  exact ⟨h hx.1, hx.2.1, h hx.2.2⟩
theorem logCoord_parameter_mem {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (j : Fin C.c) : C.y j ∈ R := by
  have hs : C.y j ∈ spanIn R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) :=
    Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  rw [← C.maxl] at hs
  exact hs.1
theorem logCoord_residueCoord_mem {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (l : Fin C.d) : C.W l ∈ R := by
  have h := (C.res.1 (MvPolynomial.X l) (MvPolynomial.X_ne_zero l)).1
  simpa using h
private theorem mem_spanIn_iff_mem_span {R : Subalgebra k K} {S : Set K} {x : K} :
    x ∈ spanIn R S ↔ x ∈ Submodule.span R S := Iff.rfl
private theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R)
    (hx : x ∈ spanIn R S) : r * x ∈ spanIn R S := by
  have h := (Submodule.span R S).smul_mem (⟨r, hr⟩ : R) (LogOrder.mem_spanIn_iff_mem_span.mp hx)
  exact LogOrder.mem_spanIn_iff_mem_span.mpr h
private theorem coeff_mul_mem_spanIn_of_degree_le {R : Subalgebra k K} {S : Set K} {σ : Type} {n : ℕ} {G F : MvPowerSeries σ K}
    (hG : HasCoeffsIn (R : Set K) G) (hF : ∀ d : σ →₀ ℕ, d.degree ≤ n → coeff d F ∈ spanIn R S) :
    ∀ d : σ →₀ ℕ, d.degree ≤ n → coeff d (G * F) ∈ spanIn R S := by
  classical
  intro d hd
  rw [coeff_mul, LogOrder.mem_spanIn_iff_mem_span]
  refine Submodule.sum_mem (Submodule.span R S) ?_
  intro p hp
  have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h2 : p.2.degree ≤ n := by
    have : d.degree = p.1.degree + p.2.degree := by
      rw [← hp']
      exact map_add Finsupp.degree _ _
    omega
  exact LogOrder.mem_spanIn_iff_mem_span.mp (mul_mem_spanIn (hG p.1) (hF p.2 h2))
private theorem coeff_subst_mem_spanIn_of_degree_le (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) {R : Subalgebra k K} {S : Set K} {σ σ' : Type} [Finite σ]
    {n : ℕ} (cc : σ → MvPowerSeries σ' K) (hcc : ∀ i, HasCoeffsIn (R : Set K) (cc i) ∧ constantCoeff (cc i) = 0)
    {F : MvPowerSeries σ K} (hF : ∀ d : σ →₀ ℕ, d.degree ≤ n → coeff d F ∈ spanIn R S) :
    ∀ d : σ' →₀ ℕ, d.degree ≤ n → coeff d (subst cc F) ∈ spanIn R S := by
  intro d hd
  rw [LogCharts.LogOrder.coeff_subst_eq_coeff_subst_truncLe cc (fun i => (hcc i).2) n F d hd]
  have hT : HasCoeffsIn (spanIn R S) (LogCharts.LogOrder.truncLe n F) := by
    intro e
    rw [LogCharts.LogOrder.coeff_truncLe]
    split_ifs with he
    · exact hF e he
    · exact LogOrder.mem_spanIn_iff_mem_span.mpr (Submodule.zero_mem _)
  exact hSA.coefIn_subst hcc hT d
private theorem logOrderLE_iff {π : IdealSheaf k K} {R : Subalgebra k K} {I : Set K} {n : ℕ} :
    LogOrderLE π R I n ↔ ∃ (c : LogCoordinates R (π R)) (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
      (∀ f, constantCoeff (τ f) = f) ∧ IsLogTranslation c 1 τ ∧
        ∃ f ∈ I, ∃ d : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) →₀ ℕ, d.degree ≤ n ∧ IsUnitIn R (coeff d (τ f)) := Iff.rfl
theorem logOrderLE_spanIn_iff_of_dominates (hB : SubalgebraSpectrumProperties k) (hTP : LogCharts.ExistsUniqueTaylorMapAtPoint k) (hSA : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) (hMU : LogCharts.TaylorPreservesMonomialDivisor k) {π : IdealSheaf k K}
    {R R' : Subalgebra k K} (hdom : Dominates R' R) (hpt : IsPoint R) (hpt' : IsPoint R') (hπR : π R ⊆ R)
    (hπ' : π R' ⊆ spanIn R' (π R)) (J : Set K) (hJ : J ⊆ R)
    (hrel : ∀ C : LogCoordinates R (π R), ∃ C' : LogCoordinates R' (π R'), ∀ τ τ', LogCharts.IsTaylorMap (k := k) C.e C.y C.W 1 τ →
      LogCharts.IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
      ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
        LogCharts.IsReparametrization R' cc ∧ ∀ f, τ f = subst cc (τ' f))
    (hgood : IsLogRegular π R) (n : ℕ) : LogOrderLE π R' (spanIn R' J) n ↔ LogOrderLE π R J n := by
  classical
  have hRR' : R ≤ R' := hdom.1
  constructor
  · intro h
    obtain ⟨C', τ', h0', hT', f', hf', d', hd', hu'⟩ := logOrderLE_iff.mp h
    obtain ⟨c⟩ := hgood
    obtain ⟨τ, h0, hT, hk⟩ := (hTP K π R hpt c).1 1
    have hk1 : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := hk R.one_mem
    have hk' : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τ' f) := LogCharts.LogOrder.hasCoeffsIn_taylor_of_isLogTranslation hTP hpt' C' τ' h0' hT'
    have hQ : ∀ a ∈ c.Q, LogCharts.laurentMonomial c.e a ∈ R' ∧ π R' ⊆ radical R' {LogCharts.laurentMonomial c.e a} := by
      intro a ha
      have hm := laurentMonomial_mem_of_mem_cone c ha
      refine ⟨hRR' hm, ?_⟩
      intro x hx
      exact spanIn_subset_radical_singleton (hRR' hm) (fun z hz => radical_mono_subalgebra hRR' (subset_radical_laurentMonomial c hπR ha hz)) (hπ' hx)
    have hsc : integralTaylorExponents hSA τ' h0' R' c.e = ⊤ :=
      integralTaylorExponents_eq_top_of_closure_eq_top hMU hSA hpt' C' τ' h0' hT' hk' c.e c.Q c.gen hQ
    obtain ⟨hh, hhc, hrelτ⟩ := exists_subst_eq_of_integralTaylorExponents_eq_top hTP hSA hpt c τ h0 hT τ' h0' hsc
      (fun j => hk' _ (hRR' (logCoord_parameter_mem c j))) (fun l => hk' _ (hRR' (logCoord_residueCoord_mem c l)))
    obtain ⟨S', hS'⟩ : ∃ S' : Set K, nonUnits R' = spanIn R' S' :=
      ⟨_, C'.maxl⟩
    by_contra hcon
    have hlowR : ∀ f ∈ J, ∀ d : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) →₀ ℕ, d.degree ≤ n →
        coeff d (τ f) ∈ spanIn R' S' := by
      intro f hf d hd
      rw [← hS']
      apply hdom.2
      refine ⟨hk1 f (hJ hf) d, fun hu => hcon ?_⟩
      exact logOrderLE_iff.mpr ⟨c, τ, h0, hT, f, hf, d, hd, hu⟩
    have hlowJ : ∀ f ∈ J, ∀ d : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) →₀ ℕ, d.degree ≤ n →
        coeff d (τ' f) ∈ spanIn R' S' := by
      intro f hf
      rw [hrelτ f]
      exact coeff_subst_mem_spanIn_of_degree_le hSA hh hhc (hlowR f hf)
    have hspan : ∀ x ∈ Submodule.span R' J, ∀ d : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) →₀ ℕ, d.degree ≤ n →
        coeff d (τ' x) ∈ spanIn R' S' := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact hlowJ y hy
      | zero =>
        intro d _
        simp only [map_zero]
        exact LogOrder.mem_spanIn_iff_mem_span.mpr (Submodule.zero_mem _)
      | add x y _ _ hx hy =>
        intro d hd
        simp only [map_add]
        exact LogOrder.mem_spanIn_iff_mem_span.mpr (Submodule.add_mem _ (LogOrder.mem_spanIn_iff_mem_span.mp (hx d hd)) (LogOrder.mem_spanIn_iff_mem_span.mp (hy d hd)))
      | smul a x _ hx =>
        have hax : a • x = (a : K) * x := by simp [Algebra.smul_def]
        rw [hax, map_mul]
        exact coeff_mul_mem_spanIn_of_degree_le (hk' _ a.2) hx
    have hfin := hspan f' (LogOrder.mem_spanIn_iff_mem_span.mp hf') d' hd'
    rw [← hS'] at hfin
    exact hfin.2 hu'
  · intro h
    obtain ⟨c, τ, h0, hT, f, hf, d, hd, hu⟩ := logOrderLE_iff.mp h
    obtain ⟨C', hC'⟩ := hrel c
    obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R' hpt' C').1 1
    have hk' : ∀ f ∈ R', HasCoeffsIn (R' : Set K) (τ' f) := hk R'.one_mem
    obtain ⟨cc, hcc, hτ⟩ := hC' τ τ' ⟨h0, hT⟩ ⟨h0', hT'⟩
    obtain ⟨hcc1, -⟩ := hcc
    refine logOrderLE_iff.mpr ⟨C', τ', h0', hT', f, LogOrder.mem_spanIn_iff_mem_span.mpr (Submodule.subset_span hf), ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨S', hS'⟩ : ∃ S' : Set K, nonUnits R' = spanIn R' S' :=
      ⟨_, C'.maxl⟩
    have hlow : ∀ e : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) →₀ ℕ, e.degree ≤ n → coeff e (τ' f) ∈ spanIn R' S' := by
      intro e he
      rw [← hS']
      exact ⟨hk' f (hRR' (hJ hf)) e, hcon e he⟩
    have hfin := coeff_subst_mem_spanIn_of_degree_le hSA cc hcc1 hlow d hd
    rw [← hτ f, ← hS'] at hfin
    exact hfin.2 (isUnitIn_of_le hRR' hu)
end Foliation.Compat.Algebra.LogOrder
