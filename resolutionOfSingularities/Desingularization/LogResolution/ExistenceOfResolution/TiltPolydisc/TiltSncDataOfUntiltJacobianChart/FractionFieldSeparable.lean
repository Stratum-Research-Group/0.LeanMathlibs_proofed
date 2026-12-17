import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientEmbeddingUnique
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SeparableClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.FractionFieldSeparable
section
section
open IsLocalRing Polynomial
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.fraction_field_finite_separable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.FractionFieldFiniteSeparable V Λ kb := by
  intro K Kb _ _ _ _ _ _ jj F Fb red D T Tb P τP R Rb S' _ C' L Lb A' σ' z δ f₀ Del μ hH hz ιK hιK
  letI iKL : Algebra Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := ιK.toAlgebra
  obtain ⟨-, -, hset, -, h1, h2, -⟩ := hH
  obtain ⟨-, -, -, -, -, -, -, hft, -, hpz, -, -, -, -, -, -, -, -, -, -, hz', hreg, -⟩ := h1.1.1
  haveI : IsRegularLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := hreg
  haveI hdom : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := _root_.IsRegularLocalRing.isDomain _
  have hbij := hset.2.1
  let e := RingEquiv.ofBijective D.ιb hbij
  let ρ : D.S →+* Kb := (D.Rb.val.toRingHom).comp (e.symm.toRingHom.comp (Ideal.Quotient.mk _))
  have hρ : ∀ s : D.S, ιK (ρ s) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ s)) :=
    fun s => hιK (e.symm (Ideal.Quotient.mk _ s)) s (e.apply_symm_apply _)
  have hρ0 : ∀ s : D.S, ρ s = 0 → s ∈ Ideal.span {(p : D.S)} := by
    intro s hs
    have h0 : e.symm (Ideal.Quotient.mk _ s) = 0 := Subtype.ext hs
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← map_eq_zero_iff e.symm e.symm.injective, h0]
  obtain ⟨hz2, -, halg⟩ := h2.2
  have hsep : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, IsSeparable Kb (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b) ∧
      IsIntegral Kb (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b) := by
    intro b
    obtain ⟨f, hlc, hev, hs⟩ := halg b
    set g := f.map ρ
    have hgm : g.map ιK = f.map ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z).comp L.Φ)) := by
      rw [Polynomial.map_map]; congr 1; ext s; exact hρ s
    have hg0 : g ≠ 0 := by
      intro h0
      have hc := congrArg (fun q => Polynomial.coeff q f.natDegree) h0
      simp only [g, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hlc (hρ0 _ hc)
    have hev' : aeval (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b) g = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      change eval _ (g.map ιK) = 0
      rw [hgm, ← Polynomial.map_map, eval_map, eval₂_at_apply, hev, map_zero]
    have hgs : g.Separable := by
      rw [← Polynomial.separable_map ιK, hgm]; exact hs
    have hint : IsIntegral Kb (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b) :=
      (IsAlgebraic.isIntegral ⟨g, hg0, hev'⟩)
    exact ⟨hgs.of_dvd (minpoly.dvd Kb _ hev'), hint⟩
  obtain ⟨algΛ', hftΛ, hcomp⟩ := hft
  letI : Algebra Λ S' := algΛ'.toAlgebra
  obtain ⟨G, hG⟩ := hftΛ.out
  let ψL : S' →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) _).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z)
  set Sx : Set (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := ψL '' (G : Set S') with hSx
  haveI : Finite Sx := (G.finite_toSet.image _).to_subtype
  have hS : ∀ x ∈ Sx, IsSeparable Kb x ∧ IsIntegral Kb x := by
    rintro _ ⟨g, -, rfl⟩; exact hsep _
  have hψ : ∀ s : S', ψL s ∈ IntermediateField.adjoin Kb Sx := by
    intro s
    have hs : s ∈ Algebra.adjoin Λ (G : Set S') := by rw [hG]; trivial
    induction hs using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | algebraMap a =>
      have e1 : algebraMap Λ S' a = L.Φ (D.algΛ a) := by show algΛ' a = _; rw [← hcomp]; rfl
      rw [e1]
      show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z (L.Φ (D.algΛ a))) ∈ _
      rw [← hρ]
      exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hB : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b ∈ IntermediateField.adjoin Kb Sx := by
    intro b
    obtain ⟨b₀, s₀, hs₀, e'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz b
    have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem z hpz hs₀
    have hne : ψL s₀ ≠ 0 := by
      show algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀) ≠ 0
      exact (map_ne_zero_iff _ (IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) _)).2 hu.ne_zero
    have : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b = ψL b₀ / ψL s₀ := by
      rw [eq_div_iff hne, mul_comm]
      show _ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀)
      rw [← e', map_mul]; rfl
    rw [this]; exact div_mem (hψ b₀) (hψ s₀)
  have htop : IntermediateField.adjoin Kb Sx = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) c
    exact div_mem (hB a) (hB b)
  haveI : Algebra.IsSeparable Kb (IntermediateField.adjoin Kb Sx) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable Kb _).2 fun x hx => (hS x hx).1
  haveI : FiniteDimensional Kb (IntermediateField.adjoin Kb Sx) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hS x hx).2
  refine ⟨?_, ⟨fun x => IntermediateField.isSeparable_of_mem_isSeparable Kb _ (L := IntermediateField.adjoin Kb Sx)
    (by rw [htop]; trivial)⟩⟩
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq htop).trans
    (IntermediateField.topEquiv (F := Kb) (E := FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)))).toLinearEquiv

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.FractionFieldSeparable
