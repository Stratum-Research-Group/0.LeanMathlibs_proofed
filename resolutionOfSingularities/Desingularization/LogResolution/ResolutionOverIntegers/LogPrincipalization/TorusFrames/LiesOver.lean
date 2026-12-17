import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WindowPersistence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem dominates_refl (R : Subalgebra Λ K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra Λ K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, fun _ h => h₁.2 (h₂.2 h)⟩

theorem isCentredAt_of_dominates {w : LocalSeminorm Λ K} {R R' : Subalgebra Λ K} (hc : w.IsCentredAt R') (hd : Dominates R' R) :
    w.IsCentredAt R := by
  refine ⟨hd.1.trans hc.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := hc.2 f (hd.1 hf)
  refine ⟨h1, ?_⟩
  rw [h2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    have : f ∈ nonUnitsIn R := ⟨hf, hn⟩
    exact (hd.2 this).2

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace Λ K} {J : IdealSheaf Λ K} {S : Subalgebra Λ K} (h : S ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates S R := by
  obtain ⟨R, hR, _, _, _, _, _, _, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem isOpenSubspace_self (hV : VarietyProperties Λ) [FaithfulSMul Λ K] {W : PointSpace Λ K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨le_rfl, fun _ hR => hV.pt hW hR⟩

theorem spanIn_spanIn (R : Subalgebra Λ K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  simp

theorem radicalIn_spanIn (R : Subalgebra Λ K) (S : Set K) : ToricExtension.radicalIn R (spanIn R S) = ToricExtension.radicalIn R S := by
  unfold ToricExtension.radicalIn
  rw [spanIn_spanIn]

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]

theorem isCentredAt_comapBase_of_restrictsTo {w₂ : LocalSeminorm Λ K₂} {w : LocalSeminorm Λ K} (hres : w₂.RestrictsTo w) {R : Subalgebra Λ K₂}
    (hc : w₂.IsCentredAt R) : w.IsCentredAt (comapBase (K := K) R) := by
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hres.1]
    intro x hx
    exact hc.1 hx
  · have hf' : algebraMap K K₂ f ∈ R := hf
    obtain ⟨h1, h2⟩ := hc.2 _ hf'
    rw [hres.2 f]
    refine ⟨h1, ?_⟩
    rw [h2]
    have key : IsUnitIn R (algebraMap K K₂ f) ↔ IsUnitIn (comapBase (K := K) R) f := by
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨hf, fun h => b (by rw [h, map_zero]), ?_⟩
        show algebraMap K K₂ f⁻¹ ∈ R
        rw [map_inv₀]; exact c
      · rintro ⟨a, b, c⟩
        refine ⟨hf', fun h => b ((algebraMap K K₂).injective (by rw [h, map_zero])), ?_⟩
        have : algebraMap K K₂ f⁻¹ ∈ R := c
        rwa [map_inv₀] at this
    rw [key]

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem liesOver_normalizedBlowup (W : PointSpace Λ K) (J : IdealSheaf Λ K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup W J) W := fun _ h => exists_dominates_of_mem_normalizedBlowup h

theorem liesOver_self (W : PointSpace Λ K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W W := fun R _ => ⟨R, ‹_›, dominates_refl R⟩

theorem isDominatedByMonomials_of_isPrincipalAt (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hPt : ValuativePointProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j}
    {t J : IdealSheaf Λ K} {R : Subalgebra Λ K} {w : LocalSeminorm Λ K} (ht : F.IsAdmissibleIdeal F.X t) (hJ : F.IsAdmissibleIdeal F.X J)
    (hR : R ∈ normalizedBlowup F.X t) (hG : IsLogRegular (pullback F.X F.π) R) (hc : w.IsCentredAt R) (hP : IsPrincipalAt (pullback F.X J) R) :
    IsDominatedByMonomials F t J w := by
  have hXv : IsNormalVariety F.X := F.var
  have hNv : IsNormalVariety (normalizedBlowup F.X t) := (hN.var hXv ht.1).1
  obtain ⟨g, hg⟩ := hP
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_mem_normalizedBlowup hR
  have hloc : IsLocalSubalgebra R := hPt.cen_loc hc
  have hpi := hI.pull_idl hXv (isOpenSubspace_self hV hNv) (liesOver_normalizedBlowup F.X t) hJ.1
  have hat := hI.at_pt (isOpenSubspace_self hV hNv) hpi.1 hR
  have hgmem : g ∈ spanIn R {g} := Submodule.subset_span rfl
  have hgR : g ∈ R := hat.1 (hg ▸ hgmem)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat
    have hf : f ∈ pullback F.X J R := hT ▸ Submodule.subset_span hfT
    rw [hg] at hf
    have : f ∈ (Submodule.span R ({0} : Set K)) := hf
    rw [Submodule.span_singleton_eq_bot.2 rfl] at this
    exact hf0 ((Submodule.mem_bot R).1 this)
  have hcos := hpi.2.1 (pullback F.X F.π) hJ.2.2 R hR
  rw [hI.pull_pull hXv hXv (liesOver_self F.X) hloc ⟨R₀, hR₀, hd⟩, hg, radicalIn_spanIn] at hcos
  refine ⟨R, hR, hG, hc, {g}, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hgR, hg0, hcos⟩
  · simp only [Finset.coe_singleton]; rw [hg]
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    rw [hm]
    have hn := hPt.norm (J := pullback F.X J) hNv hR hc (Set.finite_singleton g) (Set.singleton_nonempty g)
      (Set.singleton_subset_iff.2 hgR) hg
    rw [← hPt.norm_pull hXv hNv (liesOver_normalizedBlowup F.X t) hJ.1 ⟨R, hR, hc⟩]
    exact hn.2 g (hg ▸ hgmem)

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
