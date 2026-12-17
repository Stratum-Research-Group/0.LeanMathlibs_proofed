import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExtensionByClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mul_mem_of_spanIn_eq {R' : Subalgebra k K} {I : Set K} (hI : spanIn R' I = I) {c x : K} (hc : c ∈ R') (hx : x ∈ I) :
    c * x ∈ I := by
  rw [← hI]
  have : c * x = (⟨c, hc⟩ : R') • x := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

theorem add_mem_of_spanIn_eq {R' : Subalgebra k K} {I : Set K} (hI : spanIn R' I = I) {x y : K} (hx : x ∈ I) (hy : y ∈ I) :
    x + y ∈ I := by
  rw [← hI] at hx hy ⊢
  exact Submodule.add_mem _ hx hy

theorem zero_mem_of_spanIn_eq {R' : Subalgebra k K} {I : Set K} (hI : spanIn R' I = I) : (0 : K) ∈ I := by
  rw [← hI]; exact Submodule.zero_mem _

theorem spanIn_subset_extendByClosure {R : Subalgebra k K} {V' : PointSpace k K} {J : IdealSheaf k K}
    (hJ : ∀ R' ∈ V', spanIn R' (J R') = J R') {T : Set K} (hT : T ⊆ extendByClosure V' J R) :
    spanIn R T ⊆ extendByClosure V' J R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact ⟨R.zero_mem, fun R' hR' _ => zero_mem_of_spanIn_eq (hJ R' hR')⟩
  | add y z _ _ hy hz =>
    exact ⟨R.add_mem hy.1 hz.1, fun R' hR' hle => add_mem_of_spanIn_eq (hJ R' hR') (hy.2 R' hR' hle) (hz.2 R' hR' hle)⟩
  | smul c y _ hy =>
    have e : (c • y : K) = (c : K) * y := rfl
    rw [e]
    exact ⟨R.mul_mem c.2 hy.1, fun R' hR' hle => mul_mem_of_spanIn_eq (hJ R' hR') (hle c.2) (hy.2 R' hR' hle)⟩

theorem isMonomialIdealAt_extendByClosure_of_toricAdicChart (hB : ChartAxioms k) (hTM : ChartMonomialExpansionProperties k) (hMI : IntegralClosureMonomialIdealOnChart k) {p : ℕ} (hp : p.Prime)
    (hpu : ¬ IsUnit (p : k)) {A R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A)
    (hα : unitMonomial e α ∈ nonUnitsIn R) {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)}
    (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) {V' : PointSpace k K} {J : IdealSheaf k K}
    (hgen : ∀ R' ∈ V', R ≤ R' → R' ∈ spec R)
    (hJid : ∀ R' ∈ V', spanIn R' (J R') = J R')
    (hJmono : ∀ R' ∈ V', Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt π D J R')
    (hcos : IsCosupportedIn V' J π)
    (hicl : ∀ R' ∈ V', idealIntegralClosure R' (J R') = J R') :
    IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) (extendByClosure V' J) R := by
  obtain ⟨S0, hS0, -⟩ := T.toric.1.exists_minimal_closure_eq
  have hsat := T.toric.2.1
  obtain ⟨g0, hg0⟩ : ∃ (m : ℕ) (g : Fin m → Fin r → ℤ), AddSubmonoid.closure (Set.range g) = Q := by
    refine ⟨S0.card, fun i => (S0.equivFin.symm i : Fin r → ℤ), ?_⟩
    rw [← hS0]; congr 1; ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (S0.equivFin.symm i).2
    · intro hx; exact ⟨S0.equivFin ⟨x, hx⟩, by simp⟩
  obtain ⟨g, hg⟩ := hg0
  subst hg
  set Q := AddSubmonoid.closure (Set.range g) with hQdef
  obtain ⟨hA, hV, -, -, -, -, -⟩ := hTM K A p Q e α β hp hpu T R hRA hα
  obtain ⟨hloc, -, -⟩ := hB.pt ⟨A, hch, hRA⟩
  have hQR : ∀ a ∈ Q, unitMonomial e a ∈ R := fun a ha => unitMonomial_mem_of_mem_spec T hRA ha
  have h1max : (1 : K) ∉ nonunitMonomialIdeal R e Q := by
    intro h1
    have : (1 : K) ∈ spanIn R (nonUnitsIn R) := Submodule.span_mono (by rintro y ⟨-, -, -, hy⟩; exact hy) h1
    rw [hB.nonU_add hloc] at this
    exact this.2 (isUnitIn_one R)
  have hbdS : ∀ S ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D S ⊆ S := by
    intro S hS
    have hπS : π S ⊆ S := by
      rw [(hbd S hS).1]
      exact spanIn_subset_of_subset (by rintro y rfl; exact unitMonomial_mem_of_mem_spec T hS T.αmem)
    exact spanIn_subset_of_subset (by rintro y ⟨a, ha, b, hb, rfl⟩; exact S.mul_mem (hπS ha) hb.1)
  have hrad : ∀ S ∈ spec A, radicalIn S (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D S) = radicalIn S {unitMonomial e β} :=
    fun S hS => (hbd S hS).2
  apply Set.Subset.antisymm
  swap
  · exact spanIn_subset_extendByClosure hJid Set.inter_subset_left
  intro f hf
  by_cases hf0 : f = 0
  · rw [hf0]; exact Submodule.zero_mem _
  obtain ⟨s, h, hexp, hfs⟩ := hA f hf.1 hf0
  have key : ∀ q ∈ s, ∀ R' ∈ V', R ≤ R' → unitMonomial e q ∈ J R' := by
    intro q hq R' hR' hle
    have hqQ : q ∈ Q := hexp.1 hq
    have hR'R := hgen R' hR' hle
    obtain ⟨hloc', hlocOf⟩ := hB.spec_iff.1 hR'R
    have hR'A : R' ∈ spec A := hB.trans hRA hR'R
    by_cases hαu : IsUnitIn R' (unitMonomial e α)
    · have h1π : (1 : K) ∈ π R' := by
        rw [(hbd R' hR'A).1]
        exact LocalToricChart.mem_spanIn_singleton.2 ⟨_, hαu.2.2, by rw [inv_mul_cancel₀ hαu.2.1]⟩
      obtain ⟨-, n, hn⟩ := hcos R' hR' h1π
      rw [one_pow, hJid R' hR'] at hn
      have := mul_mem_of_spanIn_eq (hJid R' hR') (hle (hQR q hqQ)) hn
      rwa [mul_one] at this
    have hαN : unitMonomial e α ∈ nonUnitsIn R' := ⟨unitMonomial_mem_of_mem_spec T hR'A T.αmem, hαu⟩
    set E' : Set (Fin r → ℤ) := {a | a ∈ Q ∧ unitMonomial e a ∈ J R'} with hE'def
    have hE'i : IsMonoidIdeal Q E' := ⟨fun a ha => ha.1, fun a ha b hb =>
      ⟨Q.add_mem ha.1 hb, by
        rw [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents.unitMonomial_add, mul_comm]
        exact mul_mem_of_spanIn_eq (hJid R' hR') (unitMonomial_mem_of_mem_spec T hR'A hb) ha.2⟩⟩
    have hJE : J R' = monomialSpanOfSet R' e E' := by
      apply Set.Subset.antisymm
      · intro x hx
        have hm : J R' = spanIn R' (J R' ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R') := hJmono R' hR'
        rw [hm] at hx
        refine (Submodule.span_le.2 ?_ : Submodule.span R' (J R' ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R') ≤
          Submodule.span R' {f | ∃ q ∈ E', f = unitMonomial e q}) hx
        rintro y ⟨hyJ, hyM⟩
        obtain ⟨a, haQ, u, hu, rfl⟩ := exists_eq_unit_mul_unitMonomial hTM hp hpu T hR'A hαN (hrad R' hR'A) hyM
        have haJ : unitMonomial e a ∈ J R' := by
          have := mul_mem_of_spanIn_eq (hJid R' hR') hu.2.2 hyJ
          rwa [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul] at this
        have : u * unitMonomial e a = (⟨u, hu.1⟩ : R') • unitMonomial e a := rfl
        rw [SetLike.mem_coe, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ⟨haQ, haJ⟩, rfl⟩)
      · intro x hx
        rw [← hJid R' hR']
        exact (Submodule.span_mono (by rintro y ⟨a, ha, rfl⟩; exact ha.2) :
          Submodule.span R' {f | ∃ q ∈ E', f = unitMonomial e q} ≤ Submodule.span R' (J R')) hx
    have hMIc := hMI K A p Q e α β hp hpu T hch R' hR'A hαN E' hE'i
    have hJbar : J R' = monomialSpanOfSet R' e {q | q ∈ Q ∧ ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ a ∈ Q, 0 ≤ lam a) →
        (∀ a ∈ Q, IsUnitIn R' (unitMonomial e a) → lam a = 0) → ∀ b, (∀ a ∈ E', b ≤ lam a) → b ≤ lam q} := by
      rw [← hMIc, ← hJE, hicl R' hR']
    rw [hJbar]
    refine Submodule.subset_span ⟨q, ⟨hqQ, fun lam hl0 hlF b hb => ?_⟩, rfl⟩
    have hfJ : f ∈ J R' := hf.2 R' hR' hle
    rw [hJE] at hfJ
    obtain ⟨t, htR, htu, htf⟩ := (hB.span_loc hlocOf).1 hfJ
    exact forall_le_of_isReducedMonomialExpansion_of_unit_mul_mem hB hloc' hle e g hQR hsat hA hV h1max lam hl0 hlF E' b (fun a ha => ⟨ha.1, hb a ha⟩)
      htR htu hf.1 htf s h hexp hfs q hq
  rw [hfs]
  refine Submodule.sum_mem _ fun q hq => ?_
  have : unitMonomial e q * h q = (⟨h q, (hexp.2.2 q hq).1⟩ : R) • unitMonomial e q := by
    change _ = h q * unitMonomial e q; ring
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨hQR q (hexp.1 hq), fun R' hR' hle => key q hq R' hR' hle⟩,
    unitMonomial_mem_boundaryMonoid T hRA (hrad R hRA) (hbdS R hRA) (hexp.1 hq)⟩)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExtensionByClosure
