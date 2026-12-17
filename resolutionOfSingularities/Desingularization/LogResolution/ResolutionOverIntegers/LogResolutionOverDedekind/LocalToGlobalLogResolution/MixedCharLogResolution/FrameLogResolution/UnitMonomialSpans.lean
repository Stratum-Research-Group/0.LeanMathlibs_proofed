import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryCompatibleChartAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : unitMonomial e (n • a) = (unitMonomial e a) ^ n := by
  rw [← natCast_zsmul, unitMonomial_zsmul, zpow_natCast]

theorem unitMonomial_mem_of_toricAdicChart {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) {q : Fin r → ℤ} (hq : q ∈ Q) : unitMonomial e q ∈ A :=
  T.emem q hq

theorem exists_finite_unitMonomial_spanIn_eq (hB : ChartAxioms k) (hM : ChartMonomialExpansionProperties k) {p : ℕ} (hp : p.Prime) (hpu : ¬ IsUnit (p : k))
    {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {A R : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β)
    (hRA : R ∈ spec A) (hαN : unitMonomial e α ∈ nonUnitsIn R) (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β)
    (hcent : ∀ q ∈ Q, q ≠ 0 → unitMonomial e q ∈ nonUnitsIn R) {J : IdealSheaf k K}
    (hJR : J R = spanIn R (J R ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R)) (hcos : π R ⊆ radicalIn R (J R)) (hJsp : spanIn R (J R) = J R)
    (hnoeth : IsNoetherianRing R) :
    ∃ Γ : Set (Fin r → ℤ), Γ.Finite ∧ Γ ⊆ Q ∧ J R = spanIn R (unitMonomial e '' Γ) ∧
      ∃ q₁ ∈ Γ, ∃ N : ℕ, N • α - q₁ ∈ Q := by
  have hMo := hM K A p Q e α β hp hpu T R hRA hαN
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ R := fun q hq => hAR (unitMonomial_mem_of_toricAdicChart T hq)
  obtain ⟨T₀, hT₀sub, hT₀f, hT₀sp⟩ :=
    hB.fin_span (A := R) (S := J R ∩ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R) hnoeth (fun x hx => hx.2.1)
  have hJT : J R = spanIn R T₀ := by rw [hT₀sp]; exact hJR
  have hβb : unitMonomial e β ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) := by
    rw [(hbd R hRA).2]
    exact ⟨hQR β T.βint.1, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  have hex : ∀ t ∈ T₀, ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ t = u * unitMonomial e q := by
    intro t ht
    obtain ⟨-, htR, ht0, hrad⟩ := hT₀sub ht
    obtain ⟨-, a, ha⟩ := hβb
    have h2 : unitMonomial e β ^ a ∈ radicalIn R {t} := spanIn_subset_radicalIn_singleton hrad ha
    obtain ⟨-, b, hb⟩ := h2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
    refine hMo.2.2.1 t htR ht0 ⟨a * b, ?_⟩
    rw [unitMonomial_nsmul, pow_mul, ← hc, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact c.2
  choose! qf hqQ u hu htq using hex
  have hΓQ : qf '' T₀ ⊆ Q := by rintro _ ⟨t, ht, rfl⟩; exact hqQ t ht
  have hspan : spanIn R T₀ = spanIn R (unitMonomial e '' (qf '' T₀)) := by
    apply Set.Subset.antisymm
    · intro x hx
      refine (Submodule.span_le.2 (fun t ht => ?_)) hx
      rw [htq t ht]
      have e1 : u t * unitMonomial e (qf t) = (⟨u t, (hu t ht).1⟩ : R) • unitMonomial e (qf t) := rfl
      rw [e1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨qf t, ⟨t, ht, rfl⟩, rfl⟩)
    · intro x hx
      refine (Submodule.span_le.2 ?_) hx
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have e1 : unitMonomial e (qf t) = (⟨(u t)⁻¹, (hu t ht).2.2⟩ : R) • t := by
        show unitMonomial e (qf t) = (u t)⁻¹ * t
        have h := htq t ht
        calc unitMonomial e (qf t) = (u t)⁻¹ * (u t * unitMonomial e (qf t)) := by
              rw [← mul_assoc, inv_mul_cancel₀ (hu t ht).2.1, one_mul]
          _ = (u t)⁻¹ * t := by rw [← h]
      rw [e1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ht)
  have hJS : J R = spanIn R (unitMonomial e '' (qf '' T₀)) := hJT.trans hspan
  refine ⟨qf '' T₀, hT₀f.image _, hΓQ, hJS, ?_⟩
  obtain ⟨-, N, hN⟩ := hcos (by rw [(hbd R hRA).1]; exact Submodule.subset_span rfl : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ π R)
  rw [hJsp, hJS] at hN
  set E : Set (Fin r → ℤ) := {q | ∃ q' ∈ qf '' T₀, q - q' ∈ Q} with hEdef
  have hE : IsMonoidIdeal Q E := by
    refine ⟨fun q ⟨q', hq', hd⟩ => ?_, fun a ⟨q', hq', hd⟩ b hb => ⟨q', hq', ?_⟩⟩
    · have := Q.add_mem hd (hΓQ hq'); simpa using this
    · have := Q.add_mem hd hb; convert this using 1; abel
  have hNE : unitMonomial e (N • α) ∈ monomialSpanOfSet R e E := by
    rw [unitMonomial_nsmul]
    refine spanIn_mono le_rfl ?_ hN
    rintro _ ⟨q', hq', rfl⟩
    exact ⟨q', ⟨q', hq', by simp⟩, rfl⟩
  obtain ⟨b, hbQ, hbU, hbE⟩ := (hMo.2.2.2.2.1 E hE (N • α) (Q.nsmul_mem T.αmem N)).1 hNE
  have hb0 : b = 0 := by
    by_contra h
    exact (hcent b hbQ h).2 hbU
  rw [hb0, add_zero] at hbE
  obtain ⟨q₁, hq₁, hd⟩ := hbE
  exact ⟨q₁, hq₁, N, hd⟩

theorem spanIn_subset_spanIn_of_mul_mem {A₁ R' : Subalgebra k K} (hle : A₁ ≤ R') {X Y : Set K} (d : K → K)
    (hd : ∀ x ∈ X, d x ≠ 0 ∧ d x * x ∈ spanIn A₁ Y) (hinv : ∀ x ∈ X, (d x)⁻¹ ∈ R') :
    spanIn R' X ⊆ spanIn R' Y := by
  intro z hz
  refine (Submodule.span_le.2 (fun x hx => ?_)) hz
  have e1 : x = (⟨(d x)⁻¹, hinv x hx⟩ : R') • (d x * x) := by
    show x = (d x)⁻¹ * (d x * x)
    rw [← mul_assoc, inv_mul_cancel₀ (hd x hx).1, one_mul]
  rw [e1]
  exact Submodule.smul_mem _ _ (spanIn_mono hle subset_rfl (hd x hx).2)

theorem exists_isUnitIn_spanIn_eq_on_spec_away (hB : ChartAxioms k) {A₁ R : Subalgebra k K} (hR : R ∈ spec A₁) {S₀ S : Set K}
    (hS₀f : S₀.Finite) (hSf : S.Finite) (heq : spanIn R S₀ = spanIn R S) :
    ∃ g ∈ A₁, IsUnitIn R g ∧ ∀ R' ∈ spec (away A₁ g), spanIn R' S₀ = spanIn R' S := by
  have hloc : IsLocalizationOf A₁ R := (hB.spec_iff.1 hR).2
  have h1 : ∀ x ∈ S₀, ∃ b ∈ A₁, IsUnitIn R b ∧ b * x ∈ spanIn A₁ S := by
    intro x hx
    have : x ∈ spanIn R S := by rw [← heq]; exact Submodule.subset_span hx
    exact (hB.span_loc hloc).1 this
  have h2 : ∀ x ∈ S, ∃ b ∈ A₁, IsUnitIn R b ∧ b * x ∈ spanIn A₁ S₀ := by
    intro x hx
    have : x ∈ spanIn R S₀ := by rw [heq]; exact Submodule.subset_span hx
    exact (hB.span_loc hloc).1 this
  choose! b hbA hbU hbS using h1
  choose! c hcA hcU hcS using h2
  set W : Set K := (fun x => (b x)⁻¹) '' S₀ ∪ (fun x => (c x)⁻¹) '' S
  have hWf : W.Finite := (hS₀f.image _).union (hSf.image _)
  have hWR : W ⊆ R := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (hbU x hx).2.2
    · exact (hcU x hx).2.2
  obtain ⟨g, hgA, hgU, hWg⟩ := hB.spread hR hWf hWR
  refine ⟨g, hgA, hgU, fun R' hR' => ?_⟩
  have hgR' : away A₁ g ≤ R' := (hB.spec_iff.1 hR').2.1
  have hA₁R' : A₁ ≤ R' := fun x hx => hgR' (Algebra.subset_adjoin (Or.inl hx))
  apply Set.Subset.antisymm
  · exact spanIn_subset_spanIn_of_mul_mem hA₁R' b (fun x hx => ⟨(hbU x hx).2.1, hbS x hx⟩)
      (fun x hx => hgR' (hWg (Or.inl ⟨x, hx, rfl⟩)))
  · exact spanIn_subset_spanIn_of_mul_mem hA₁R' c (fun x hx => ⟨(hcU x hx).2.1, hcS x hx⟩)
      (fun x hx => hgR' (hWg (Or.inr ⟨x, hx, rfl⟩)))

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
