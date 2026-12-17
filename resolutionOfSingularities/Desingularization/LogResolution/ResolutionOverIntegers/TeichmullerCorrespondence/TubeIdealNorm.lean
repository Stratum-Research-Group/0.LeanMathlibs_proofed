import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RestrictToLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CoherentIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem biSup_eq_of_forall_le (g : K → ℝ) (T : Finset K) {s : K} (hs : s ∈ T) (hg0 : ∀ f, 0 ≤ g f)
    (hle : ∀ f ∈ T, g f ≤ g s) : (⨆ f ∈ T, g f) = g s := by
  have hb : ∀ f, (⨆ (_ : f ∈ T), g f) ≤ g s := fun f => by
    by_cases hf : f ∈ T
    · rw [ciSup_pos hf]; exact hle f hf
    · have : IsEmpty (f ∈ T) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]; exact hg0 s
  apply le_antisymm (ciSup_le hb)
  exact le_ciSup_of_le ⟨g s, by rintro _ ⟨f, rfl⟩; exact hb f⟩ s (by rw [ciSup_pos hs])

theorem exists_mem_tube_agree_idealNorm_eq_iSup (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k)
    {jj : ℕ} (F : EquivariantBoundaryVariety k K jj) (A : Subalgebra k K) (πA : K) (T : Finset K)
    (hch : IsNormalAffineChart A) (hsub : spec A ⊆ F.X) (hπ : ∀ R ∈ spec A, pullback F.X F.π R = spanIn R {πA})
    (hπA : πA ∈ A) (hT : ∀ f ∈ T, f ∈ A)
    (hm : ∃ m : ℕ, ∃ c : T → K, πA ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ A)
    (w : LocalSeminorm k K) (R : Subalgebra k K)
    (hRn : R ∈ normalizedBlowup (spec A) (fun R => spanIn R (T : Set K))) (cR : w.IsCentredAt R) (hp : w.v πA ≠ 0) :
    ∃ wr : LocalSeminorm k K, wr ∈ F.tube (spec A) ∧ wr.IsCentredAt R ∧ (∀ h ∈ A, wr.v h = w.v h) ∧
      idealNorm (spec A) (fun R => spanIn R (T : Set K)) wr = ⨆ f ∈ T, w.v f := by
  have hT' : (T : Set K) ⊆ A := fun f hf => hT f hf
  obtain ⟨s, hsT, hs0, hRs⟩ := exists_mem_spec_normalizedBlowupChart_of_mem hV hN hch hT' (fun _ _ => rfl) hRn
  obtain ⟨-, -, hAR, hTs⟩ := normalizedBlowupChart_le_and_div_mem_of_mem_spec hB hRs
  have hA : A ≤ w.R := hAR.trans cR.1
  obtain ⟨m, c, hπm, hc⟩ := hm
  have hπs : πA ^ m / s ∈ R := by
    rw [hπm, Finset.sum_div]
    exact Subalgebra.sum_mem _ fun f _ => by
      rw [mul_div_assoc]; exact mul_mem (hAR (hc f)) (hTs f (Finset.mem_coe.2 f.2))
  have hsR : s ∈ R := hAR (hT' hsT)
  have hsv : w.v s ≠ 0 := by
    intro h0
    have e : πA ^ m = πA ^ m / s * s := (div_mul_cancel₀ _ hs0).symm
    have h1 : w.v (πA ^ m) = 0 := by rw [e, w.mul _ (cR.1 hπs) _ (cR.1 hsR), h0, mul_zero]
    rw [toFun_pow w (hA hπA)] at h1
    exact hp (pow_eq_zero_iff'.1 h1).1
  have hRL : R ≤ localizationAt A (supportIdeal w A hA) := le_localizationAt_of_mem_spec_normalizedBlowupChart w A hA hB hch.2.2 hT' (hT' hsT) hsv hRs cR
  have hLs : localizationAt A (supportIdeal w A hA) ∈ spec A := ⟨_, supportIdeal_isPrime w A hA, rfl⟩
  have hc0 : ∃ R₀ ∈ spec A, (restrictToLocalization w A hA).IsCentredAt R₀ :=
    hP.cen_ex (w := restrictToLocalization w A hA) (A := A) (le_localizationAt A _)
      (fun f hf => by rw [restrictToLocalization_toFun w A hA (le_localizationAt A _ hf)]; exact (cR.2 f (hAR hf)).1)
  have cRr := restrictToLocalization_isCentredAt w A hA hRL cR
  refine ⟨restrictToLocalization w A hA, ⟨hsub hLs, ?_, hc0⟩, cRr, fun h hh => restrictToLocalization_toFun w A hA (le_localizationAt A _ hh), ?_⟩
  · show (1 : K) ∈ F.π (localizationAt A (supportIdeal w A hA))
    rw [← CoherentIdeal.pullback_self_eq hB hG hV F.var F.idl (hsub hLs), hπ _ hLs]
    have hu : IsUnitIn (localizationAt A (supportIdeal w A hA)) πA :=
      NormalizedBlowupLocalization.isUnitIn_localizationAt (b := ⟨πA, hπA⟩) (show (⟨πA, hπA⟩ : A) ∉ supportIdeal w A hA from hp)
    exact Submodule.mem_span_singleton.2 ⟨⟨πA⁻¹, hu.2.2⟩, by
      rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hu.2.1⟩
  · rw [idealNorm_eq_toFun_of_div_mem hV hP hch hT' (fun _ _ => rfl) hc0 cRr hAR hsT hs0 hTs,
      restrictToLocalization_toFun w A hA (le_localizationAt A _ (hT' hsT))]
    refine (biSup_eq_of_forall_le w.v T hsT w.nonneg fun f hf => ?_).symm
    have e : f = f / s * s := (div_mul_cancel₀ _ hs0).symm
    have hfs := hTs f (Finset.mem_coe.2 hf)
    rw [e, w.mul _ (cR.1 hfs) _ (cR.1 hsR)]
    exact mul_le_of_le_one_left (w.nonneg s) (cR.2 _ hfs).1

theorem isCosupportedIn_spanIn (A : Subalgebra k K) (πA : K) (T : Finset K) {jj : ℕ} (F : EquivariantBoundaryVariety k K jj)
    (hπ : ∀ R ∈ spec A, pullback F.X F.π R = spanIn R {πA}) (hπA : πA ∈ A)
    (hm : ∃ m : ℕ, ∃ c : T → K, πA ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ A) :
    IsCosupportedIn (spec A) (fun R => spanIn R (T : Set K)) (pullback F.X F.π) := by
  intro R₀ hR₀ x hx
  obtain ⟨p0, hp0, rfl⟩ := hR₀
  rw [hπ _ ⟨p0, hp0, rfl⟩] at hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have hAR : A ≤ localizationAt A p0 := le_localizationAt A p0
  obtain ⟨m, c, hπm, hc⟩ := hm
  rw [Subalgebra.smul_def]
  refine ⟨mul_mem a.2 (hAR hπA), m, Submodule.subset_span ?_⟩
  show ((a : K) * πA) ^ m ∈ Submodule.span _ _
  rw [mul_pow, hπm, Finset.mul_sum]
  refine Submodule.sum_mem _ fun f _ => ?_
  have e : (a : K) ^ m * (c f * f) = ((⟨(a : K) ^ m * c f, mul_mem (pow_mem a.2 m) (hAR (hc f))⟩ :
      localizationAt A p0) : K) * f := by simp [mul_assoc]
  rw [e]
  exact Submodule.smul_mem _ (⟨(a : K) ^ m * c f, mul_mem (pow_mem a.2 m) (hAR (hc f))⟩ : localizationAt A p0)
    (Submodule.subset_span (Finset.mem_coe.2 f.2))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts
