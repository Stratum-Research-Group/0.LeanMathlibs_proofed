import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.SquareNormMembership
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.RadicalCuts
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ} {A : Type u} [CommRing A] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Sj : Ideal A) (cπ : K) (nπ : Fin r → ℤ) : Prop :=
  (∀ s ∈ Sj, ∃ N : ℕ, ∃ x ∈ R, (single 0 (algebraMap A K s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = single nπ cπ * x) ∧
  ∃ N : ℕ, (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N ∈
    Submodule.span R ((fun s => (single 0 (algebraMap A K s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (Sj : Set A))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiCutsBoundary (O : Subalgebra A K) (Sj : Ideal A) (cπ : K) (nπ : Fin r → ℤ)
    (τ : Fin r → K) : Prop :=
  ∃ h : cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D)) ∈ O,
    ∀ (Q : Ideal O) [Q.IsPrime], (Sj.map (algebraMap A O) ≤ Q ↔ (⟨_, h⟩ : O) ∈ Q)

section

variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {O : Subalgebra A K}

private theorem single_zero_injective {a b : K} (h : (single 0 a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 b) : a = b := by
  have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff 0) h
  simpa [coeff_single] using this

private theorem coeff_zero_mem_of_mem (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K)) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ R) :
    y.coeff 0 ∈ O := by
  have h : (single 0 (y.coeff 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R :=
    Algebra.mem_inf.mpr ⟨hgr y hy 0, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.single_zero_mem_constants _⟩
  have h' : (single 0 (y.coeff 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (fun x => single 0 x) '' (O : Set K) := by
    rw [← hz]; exact h
  obtain ⟨o, ho, he⟩ := h'
  have he' : o = y.coeff 0 := single_zero_injective he
  rw [← he']; exact ho

private theorem mem_of_single_zero_mem_degreeZeroPart (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K)) {x : K}
    (hx : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) : x ∈ O := by
  have h' : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (fun x => single 0 x) '' (O : Set K) := by rw [← hz]; exact hx
  obtain ⟨o, ho, he⟩ := h'
  have he' : o = x := single_zero_injective he
  rw [← he']; exact ho

private theorem coeff_zero_mul_mem_span (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K)) (Sj : Ideal A) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hy : y ∈ Submodule.span R ((fun s => (single 0 (algebraMap A K s) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (Sj : Set A))) :
    ∀ z ∈ R, (z * y).coeff 0 ∈ Submodule.span O (algebraMap A K '' (Sj : Set A)) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    intro z hzR
    obtain ⟨s, hs, rfl⟩ := hx
    rw [coeff_mul_single_apply, zero_add, neg_zero]
    exact Submodule.smul_mem _ (⟨_, coeff_zero_mem_of_mem hgr hz hzR⟩ : O) (Submodule.subset_span ⟨s, hs, rfl⟩)
  | zero => intro z _; simp
  | add x w _ _ hx hw =>
    intro z hzR
    rw [mul_add, coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hx z hzR) (hw z hzR)
  | smul c x _ hx =>
    intro z hzR
    have e : z * (c • x) = (z * (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * x := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    rw [e]
    exact hx _ (R.mul_mem hzR c.2)

private theorem exists_mem_map_of_mem_span (Sj : Ideal A) {x : K} (hx : x ∈ Submodule.span O (algebraMap A K '' (Sj : Set A))) :
    ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ Sj.map (algebraMap A O) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨O.algebraMap_mem s, Ideal.mem_map_of_mem _ hs⟩
  | zero => exact ⟨O.zero_mem, (Sj.map (algebraMap A O)).zero_mem⟩
  | add x w _ _ hx hw =>
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hw
    exact ⟨O.add_mem h1 h3, (Sj.map (algebraMap A O)).add_mem h2 h4⟩
  | smul c x _ hx =>
    obtain ⟨h1, h2⟩ := hx
    refine ⟨O.mul_mem c.2 h1, ?_⟩
    exact (Sj.map (algebraMap A O)).mul_mem_left c h2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.piCutsBoundary_of_piGeneratesBoundaryRadical {τ : Fin r → K} (hgr : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hτ : ∀ D, τ D ≠ 0 ∧ (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    {cπ : K} {nπ : Fin r → ℤ} (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K)) {Sj : Ideal A}
    (hrad : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical R Sj cπ nπ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiCutsBoundary O Sj cπ nπ τ := by
  have hτ' : ∀ D ∈ (Finset.univ : Finset (Fin r)), (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := fun D _ => (hτ D).2
  have tpow : ∀ w : Fin r → ℤ, (single (2 • w) (∏ D, τ D ^ (w D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R :=
    fun w => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_prod_weightTwo_mem hτ' w (fun D hD => absurd (Finset.mem_univ D) hD)
  have hsq : (single (2 • nπ) (cπ ^ 2) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    have := R.mul_mem hπ hπ
    rwa [single_mul_single, ← two_smul ℕ nπ, ← sq] at this
  have hsq0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_mul_prod_mem_degreeZeroPart hτ' nπ (fun D hD => absurd (Finset.mem_univ D) hD) (cπ ^ 2) hsq
  have hO : cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D)) ∈ O := mem_of_single_zero_mem_degreeZeroPart hz hsq0
  refine ⟨hO, fun Q _ => ⟨fun hQ => ?_, fun hQ => ?_⟩⟩
  · obtain ⟨N, hN⟩ := hrad.2
    set z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single nπ cπ ^ N * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) ^ N with hzdef
    have hzR : z ∈ R := R.mul_mem (R.pow_mem hπ N) (R.pow_mem (tpow (-nπ)) N)
    have hc := coeff_zero_mul_mem_span hgr hz Sj hN z hzR
    have e1 : (single nπ cπ * single nπ cπ * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        single 0 (cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D))) := by
      rw [single_mul_single, single_mul_single]
      congr 1
      · funext D; simp; ring
      · simp only [Pi.neg_apply]; ring
    have e : z * single nπ cπ ^ N = single 0 ((cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D))) ^ N) := by
      calc z * single nπ cπ ^ N
          = (single nπ cπ * single nπ cπ * single (2 • (-nπ)) (∏ D, τ D ^ ((-nπ) D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N := by
            rw [hzdef]; ring
        _ = _ := by rw [e1, single_pow, smul_zero]
    rw [e, coeff_single, Finsupp.single_eq_same] at hc
    obtain ⟨h1, h2⟩ := exists_mem_map_of_mem_span Sj hc
    have h3 : (⟨_, hO⟩ : O) ^ N ∈ Q := by
      have := hQ h2
      convert this using 1
    exact ‹Q.IsPrime›.mem_of_pow_mem N h3
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    obtain ⟨N, x, hxR, hx⟩ := hrad.1 s hs
    set c := x.coeff (-nπ) with hcdef
    have hcR : (single (-nπ) c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hgr x hxR (-nπ)
    have hs0 : algebraMap A K s ^ N = cπ * c := by
      have := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff 0) hx
      simp only [single_pow, smul_zero, coeff_single, Finsupp.single_eq_same, coeff_single_mul_apply, add_zero] at this
      exact this
    have hcc : (single (2 • (-nπ)) (c ^ 2) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
      have := R.mul_mem hcR hcR
      rwa [single_mul_single, ← two_smul ℕ (-nπ), ← sq] at this
    have hcc0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceSquareLists.single_mul_prod_mem_degreeZeroPart hτ' (-nπ) (fun D hD => absurd (Finset.mem_univ D) hD) (c ^ 2) hcc
    have hO' := mem_of_single_zero_mem_degreeZeroPart hz hcc0
    have e : (algebraMap A O s) ^ (2 * N) = (⟨_, hO⟩ : O) * ⟨_, hO'⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap, MulMemClass.coe_mul]
      rw [pow_mul', hs0]
      have hprod : (∏ D : Fin r, τ D ^ (-(nπ D))) * ∏ D : Fin r, τ D ^ (-((-nπ) D)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun D _ => ?_
        rw [Pi.neg_apply, neg_neg, ← zpow_add₀ (hτ D).1, neg_add_cancel, zpow_zero]
      calc (cπ * c) ^ 2 = cπ ^ 2 * c ^ 2 * ((∏ D : Fin r, τ D ^ (-(nπ D))) * ∏ D : Fin r, τ D ^ (-((-nπ) D))) := by
            rw [hprod]; ring
        _ = _ := by ring
    have : (algebraMap A O s) ^ (2 * N) ∈ Q := by rw [e]; exact Q.mul_mem_right _ hQ
    exact ‹Q.IsPrime›.mem_of_pow_mem _ this

end

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.BoundaryCutByPi : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (A : Type u) [CommRing A] [Algebra A K]
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (O : Subalgebra A K) (Sj : Ideal A) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R →
    (∀ D, τ D ≠ 0 ∧ (single (2 • Pi.single D (1 : ℤ)) (τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧
      (single (-(2 • Pi.single D (1 : ℤ))) (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) →
    (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R →
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K) →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiGeneratesBoundaryRadical R Sj cπ nπ → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.PiCutsBoundary O Sj cπ nπ τ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.boundary_cut_by_pi : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.BoundaryCutByPi.{u} := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgr hτ hπ hz hrad => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.piCutsBoundary_of_piGeneratesBoundaryRadical hgr hτ hπ hz hrad

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.RadicalCuts
