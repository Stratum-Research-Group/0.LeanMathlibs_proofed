import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExtendByZeroZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts Desingularization.LogResolution.ExistenceOfResolution.ToricExtension AddMonoidAlgebra
universe u
open Classical in
noncomputable def familyAlongExtendWeight {S : Type*} [CommRing S] {jj : ℕ} (r : ℕ) (𝒜 : (Fin jj → ℤ) → AddSubgroup S)
    (m : Fin (jj + r) → ℤ) : AddSubgroup S := if TailVanishes m then 𝒜 (truncateDegree m) else ⊥

theorem familyAlongExtendWeight_extendWeight {S : Type*} [CommRing S] {jj r : ℕ} (𝒜 : (Fin jj → ℤ) → AddSubgroup S) (l : Fin jj → ℤ) :
    familyAlongExtendWeight r 𝒜 (extendWeight jj r l) = 𝒜 l := by simp [familyAlongExtendWeight, tailVanishes_extendWeight, truncateDegree_extendWeight]

theorem exists_eq_extendWeight_or_not_tailVanishes {jj r : ℕ} (m : Fin (jj + r) → ℤ) : (∃ l, m = extendWeight jj r l) ∨ ¬ TailVanishes m := by
  by_cases hm : TailVanishes m
  exacts [Or.inl ⟨truncateDegree m, (extendWeight_truncateDegree hm).symm⟩, Or.inr hm]

theorem nonempty_gradedRing_familyAlongExtendWeight {S : Type*} [CommRing S] {jj : ℕ} (r : ℕ) (𝒜 : (Fin jj → ℤ) → AddSubgroup S) (hgr : GradedRing 𝒜) :
    Nonempty (GradedRing (familyAlongExtendWeight r 𝒜)) := by
  letI := hgr
  let ρW : S →+* AddMonoidAlgebra S (Fin (jj + r) → ℤ) :=
    (AddMonoidAlgebra.mapDomainRingHom S (zeroExtendAddHom jj r)).comp (ExistsZariskiChartOnPolynomialExtension.gradedCoaction 𝒜)
  have hρ : ∀ l s, s ∈ 𝒜 l → ρW s = single (extendWeight jj r l) s := fun l s hs => by
    simp only [ρW, RingHom.comp_apply, ExistsZariskiChartOnPolynomialExtension.gradedCoaction_of_mem hs, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  have hcnt : (ExistsZariskiChartOnPolynomialExtension.counit S).comp ρW = RingHom.id _ :=
    ExistsZariskiChartOnPolynomialExtension.ringHom_ext_of_graded (𝒜 := 𝒜) fun l s hs => by
      rw [RingHom.comp_apply, hρ l s hs, ExistsZariskiChartOnPolynomialExtension.counit_single, RingHom.id_apply]
  have hco : (ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom ρW).comp ρW = (ExistsZariskiChartOnPolynomialExtension.comul S).comp ρW :=
    ExistsZariskiChartOnPolynomialExtension.ringHom_ext_of_graded (𝒜 := 𝒜) fun l s hs => by
      show (ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom ρW) (ρW s) = ExistsZariskiChartOnPolynomialExtension.comul S (ρW s)
      rw [hρ l s hs, ExistsZariskiChartOnPolynomialExtension.mapCoeffRingHom_single, hρ l s hs, ExistsZariskiChartOnPolynomialExtension.comul_single]
  have hcoeff : ∀ s l, (ρW s).coeff (extendWeight jj r l) = (DirectSum.decompose 𝒜 s l : S) := fun s l => by
    have e : (ρW s).coeff = Finsupp.mapDomain (extendWeight jj r) (ExistsZariskiChartOnPolynomialExtension.gradedCoaction 𝒜 s).coeff := rfl
    rw [e, Finsupp.mapDomain_apply_of_injective extendWeight_injective, coeff_gradedCoaction]
  have E : ExistsZariskiChartOnPolynomialExtension.coactionGrading ρW = familyAlongExtendWeight r 𝒜 := by
    funext m; ext s
    change ρW s = single m s ↔ _
    rcases exists_eq_extendWeight_or_not_tailVanishes m with ⟨l, rfl⟩ | hm
    · rw [familyAlongExtendWeight_extendWeight]
      refine ⟨fun hs' => ?_, hρ l s⟩
      have e := congrArg (fun y => y.coeff (extendWeight jj r l)) hs'
      simp only [hcoeff, coeff_single, Finsupp.single_eq_same] at e
      exact e ▸ (DirectSum.decompose 𝒜 s l).2
    · rw [familyAlongExtendWeight, if_neg hm, AddSubgroup.mem_bot]
      refine ⟨fun hs' => ?_, by rintro rfl; simp⟩
      have e := congrArg (fun y => y.coeff m) hs'
      have e0 : (ρW s).coeff m = 0 := by
        have e1 : (ρW s).coeff = Finsupp.mapDomain (extendWeight jj r) (ExistsZariskiChartOnPolynomialExtension.gradedCoaction 𝒜 s).coeff := rfl
        rw [e1]
        exact Finsupp.mapDomain_notin_range _ _ (fun ⟨l, hl⟩ => hm (hl ▸ tailVanishes_extendWeight l))
      simp only [coeff_single, Finsupp.single_eq_same] at e
      rw [e0] at e; exact e.symm
  exact ⟨E ▸ ExistsZariskiChartOnPolynomialExtension.coactionGradedRing hcnt hco⟩

variable {p : ℕ} [Fact p.Prime] {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {jj : ℕ} (r : ℕ)

theorem isHomogeneousZariskiChart_boundaryVarietyExtendByZero (F : EquivariantBoundaryVariety Λ K jj) (zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X) (h : IsHomogeneousZariskiChart F zc) :
    IsHomogeneousZariskiChart (boundaryVarietyExtendByZero (r := r) F) zc := by
  obtain ⟨hinv, 𝒢, hw, h1, h2⟩ := h
  have E : ∀ M : ℕ, (fun m => (familyAlongExtendWeight r 𝒢.𝒜 m).map (Ideal.Quotient.mk (zc.C.completionIdeal ^ M)).toAddMonoidHom) =
      familyAlongExtendWeight r fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (zc.C.completionIdeal ^ M)).toAddMonoidHom := fun M => by
    funext m; unfold familyAlongExtendWeight; split_ifs <;> simp
  refine ⟨(torusGradingExtendByZero_isHomogeneous_iff F.G zc.A).2 hinv, ⟨familyAlongExtendWeight r 𝒢.𝒜, fun M => E M ▸ (nonempty_gradedRing_familyAlongExtendWeight r _ (𝒢.graded M)).some, fun m s hs => ?_,
    fun i => extendWeight jj r (𝒢.wt i), fun i => by rw [familyAlongExtendWeight_extendWeight]; exact 𝒢.ht i,
    by rw [← extendWeight_zero (jj := jj) (r := r), familyAlongExtendWeight_extendWeight]; exact 𝒢.equation_mem_zero⟩, fun i hi => ?_, fun m a ha => ?_, fun m s hs M => ?_⟩
  · rcases exists_eq_extendWeight_or_not_tailVanishes m with ⟨l, rfl⟩ | hm
    · rw [familyAlongExtendWeight_extendWeight] at hs ⊢; exact 𝒢.closed l s hs
    · rw [familyAlongExtendWeight, if_neg hm] at hs ⊢
      haveI : IsAdicComplete zc.C.completionIdeal zc.S := zc.C.complete
      refine IsHausdorff.haus (inferInstance : IsHausdorff zc.C.completionIdeal zc.S) s fun M => ?_
      obtain ⟨s', h0, h⟩ := hs M
      rw [AddSubgroup.mem_bot.1 h0, sub_zero] at h
      simpa [SModEq.zero] using h
  · show _ ∈ extendedPiece r F.G _
    rw [extendedPiece_extendWeight]; exact hw i hi
  · rcases mem_extendedPiece (G := F.G) (r := r) ha with ⟨l, rfl, h⟩ | h
    · show ∃ s ∈ familyAlongExtendWeight r 𝒢.𝒜 _, _
      rw [familyAlongExtendWeight_extendWeight]; exact h1 l a h
    · exact ⟨0, zero_mem _, by rw [show a = 0 from Subtype.ext h, map_zero, map_zero]⟩
  · change s ∈ familyAlongExtendWeight r 𝒢.𝒜 m at hs
    rcases exists_eq_extendWeight_or_not_tailVanishes m with ⟨l, rfl⟩ | hm
    · rw [familyAlongExtendWeight_extendWeight] at hs
      obtain ⟨a, ha, h⟩ := h2 l s hs M
      exact ⟨a, by show _ ∈ extendedPiece r F.G _; rw [extendedPiece_extendWeight]; exact ha, h⟩
    · rw [familyAlongExtendWeight, if_neg hm, AddSubgroup.mem_bot] at hs
      exact ⟨0, zero_mem _, 0, by simp [hs]⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
