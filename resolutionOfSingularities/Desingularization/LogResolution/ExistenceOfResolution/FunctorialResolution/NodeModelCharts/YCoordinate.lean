import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.PrincipalAffineCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.NodeSchemeStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.SemistableDataOnOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.ClosedEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.YCoordinate
open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

section
section

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.variable_not_dvd_nodeRelation (d : Fin R) : ¬ (X (Sum.inl d) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∣ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R := by
  rintro ⟨h, hh⟩
  have := congrArg (MvPolynomial.eval (fun _ => (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) hh
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation, map_sub, map_mul, eval_X, eval_C, zero_mul, zero_sub, neg_eq_zero] at this
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_mul_ycoord_eq_zero (d : Fin R) (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.ModelRing.{u} p R)
    (ha : a * Ideal.Quotient.mk _ (X (Sum.inl d)) = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at ha
  obtain ⟨g, hg⟩ := ha
  have hX : Prime (X (Sum.inl d) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := MvPolynomial.X_prime
  have hdvd : (X (Sum.inl d) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ∣ g * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.modelRelation.{u} p R :=
    ⟨f, by rw [hg, mul_comm]⟩
  rcases hX.dvd_or_dvd hdvd with ⟨h, rfl⟩ | h
  · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
    refine ⟨h, ?_⟩
    have hX0 : (X (Sum.inl d) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ≠ 0 := X_ne_zero _
    apply mul_left_cancel₀ hX0
    rw [mul_comm (X _) f, ← hg]; ring
  · exact absurd h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.variable_not_dvd_nodeRelation p R d)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.germ_ycoord_ne_zero (d : Fin R) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R d) ≠ 0 := by
  obtain ⟨P, hP, φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.exists_localization_equiv_stalk_nodeScheme p R x
  have h1 := hφ (Ideal.Quotient.mk _ (X (Sum.inl d)))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.nodeRingEquivGlobalSections_apply] at h1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate, ← h1]
  intro h0
  rw [map_eq_zero_iff φ φ.injective, IsLocalization.map_eq_zero_iff P.primeCompl] at h0
  obtain ⟨⟨m, hm⟩, hm0⟩ := h0
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.eq_zero_of_mul_ycoord_eq_zero p R d m hm0
  exact hm (this ▸ P.zero_mem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_one_le_krullDim_stalk_of_germ_mem (d : Fin R) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)
    (hx : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R d) ∈
      IsLocalRing.maximalIdeal ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x)) :
    ∃ n : ℕ, 1 ≤ n ∧ ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) = n := by
  have hreg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isRegularLocalRing_stalk_nodeScheme p R x
  have hdom := (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain.{u} ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x)).1
  have hlt : ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) < ⊤ := ringKrullDim_lt_top
  have hbot : ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) = n := by
    generalize ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) = a at hlt hbot
    induction a using WithBot.recBotCoe with
    | bot => exact absurd rfl hbot
    | coe a =>
      induction a using ENat.recTopCoe with
      | top => exact absurd hlt (lt_irrefl _)
      | coe a => exact ⟨a, rfl⟩
  refine ⟨n, ?_, hn⟩
  by_contra hlt1
  have hn0 : n = 0 := by omega
  have : Ring.KrullDimLE 0 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, hn, hn0]
  have hF : IsField ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) := Ring.KrullDimLE.isField_of_isDomain
  have hbot' : IsLocalRing.maximalIdeal ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk x) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.1 hF
  rw [hbot'] at hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.germ_ycoord_ne_zero p R d x hx

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.YCoordinate
