import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinMonomialsRegular
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AppendZeroRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndToricLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartMonomials
universe u
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange (restrictAddZero restrictAddZero_appendZeroAddHom mem_map_appendZeroAddHom_iff isToric_map_appendZeroAddHom isInterior_map_appendZeroAddHom)

def toricAdicChartCongr {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} {A₁ A₂ : Subalgebra Λ K} {r : ℕ}
    {Q₁ Q₂ : AddSubmonoid (Fin r → ℤ)} {e₁ e₂ : Fin r → Kˣ} {α₁ α₂ β₁ β₂ : Fin r → ℤ} (h1 : A₁ = A₂) (h2 : Q₁ = Q₂)
    (h3 : e₁ = e₂) (h4 : α₁ = α₂) (h5 : β₁ = β₂) (T : ToricAdicChart p A₁ Q₁ e₁ α₁ β₁) : ToricAdicChart p A₂ Q₂ e₂ α₂ β₂ := by
  subst h1 h2 h3 h4 h5; exact T

theorem adjoinToricMonoidIsChart_of_chartMonomialProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hM : ChartMonomialProperties Λ) : AdjoinToricMonoidIsChart Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ A r Q e α β hpu hAc T hU Q' q₀ hQ'T hQQ' hq₀ hD1 hD2 A' hA'
  subst hA'
  classical
  set Q'' := Q'.map (LaurentLocalization.appendZeroAddHom r 0) with hQ''
  have hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q'' := fun q hq => ⟨q, hQQ' hq, rfl⟩
  let tt : Fin 0 → Kˣ := fun i => i.elim0
  have hQ''T : IsToric Q'' := isToric_map_appendZeroAddHom Q' hQ'T
  have hα'' : Fin.append α 0 ∈ Q'' := ⟨α, hQQ' T.αmem, rfl⟩
  have hβ'' : IsInterior Q'' (Fin.append β 0) := isInterior_map_appendZeroAddHom Q' (isInterior_mono T.toric hQQ' T.βint)
  have hD1'' : ∀ a ∈ Q'', ∃ b ∈ Q, ∃ s t : ℤ, a = Fin.append (b + s • α + t • q₀) 0 := by
    rintro _ ⟨a0, ha0, rfl⟩
    obtain ⟨b, hb, s, t, h⟩ := hD1 a0 ha0
    exact ⟨b, hb, s, t, by rw [h]; rfl⟩
  have hD2'' : ∃ a ∈ Q'', ∃ s : ℤ, Fin.append (-q₀) (0 : Fin 0 → ℤ) = a + s • Fin.append α 0 := by
    obtain ⟨a, ha, s, h⟩ := hD2
    refine ⟨LaurentLocalization.appendZeroAddHom r 0 a, ⟨a, ha, rfl⟩, s, ?_⟩
    show LaurentLocalization.appendZeroAddHom r 0 (-q₀) = LaurentLocalization.appendZeroAddHom r 0 a + s • LaurentLocalization.appendZeroAddHom r 0 α
    rw [h, map_add, map_zsmul]
  have hToricFPairFlat : ToricFPairFlatOverMonoidAlgebra.{u} p := toricFPairFlatOverMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}
  have hCN := adicCompletionNoetherian.{u}
  have hRP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} p
  have hCR := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} p
  have hFL := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u}
  have hK : ∀ x : MonoidAlgebraTensor T hQ, toExtensionField T hQ tt x = 0 → ∃ N : ℕ, alphaMonomial T hQ hα'' ^ N * x = 0 :=
    fun x hx => exists_alphaMonomial_pow_mul_eq_zero_of_toExtensionField T hQ hα'' tt hq₀ hD1'' hD2'' x hx
  have hker := ker_toAdjoinMonomials_le T hQ hQ''T hα'' tt hToricFPairFlat hCN hRP hCR hFL hK
  let T'' := adjoinMonomialsChart T hQ hQ''T hα'' tt hToricFPairFlat hCN hRP hCR hFL hker hB.noeth hAc.1 hβ''
  have hQeq : Q'' = Q' := by
    ext v
    exact (mem_map_appendZeroAddHom_iff Q' v).trans Iff.rfl
  have he : appendUnits e tt = e := by
    funext i
    show Fin.append (fun i => Units.map (algebraMap K K : K →* K) (e i)) tt (Fin.castAdd 0 i) = e i
    rw [Fin.append_left]
    ext
    simp
  have hαeq : Fin.append α (0 : Fin 0 → ℤ) = α := restrictAddZero_appendZeroAddHom α
  have hβeq : Fin.append β (0 : Fin 0 → ℤ) = β := restrictAddZero_appendZeroAddHom β
  have hApeq : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q'' (appendUnits e tt) = adjoinMonomials A Q' e := by
    rw [hQeq, he]; exact adjoinMonomials_self_field_eq A Q' e
  let T' : ToricAdicChart p (adjoinMonomials A Q' e) Q' e α β := toricAdicChartCongr hApeq hQeq he hαeq hβeq T''
  have hN : ∀ x : K, IsIntegral (adjoinMonomials A Q' e) x → x ∈ adjoinMonomials A Q' e :=
    mem_of_isIntegral_of_exists_unitMonomial_mul_mem hM hB hpu T' toricFaceDuality (exists_unitMonomial_mul_mem_adjoinMonomials_of_isIntegral T.αmem hq₀ T.emem hQQ' hD1 hD2 hAc.2.2)
  exact ⟨isNormalAffineChart_adjoinMonomials e hAc hQ'T.1 hN, normalization_eq_self _ hN, ⟨T'⟩, isRegularLocalRing_adjoinMonomials_of_isUnitIn T.αmem hq₀ T.emem hQQ' hD1 hD2 hU⟩

end MonomialBaseChange

theorem adjoinToricMonoidIsChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : AdjoinToricMonoidIsChart Λ :=
  MonomialBaseChange.adjoinToricMonoidIsChart_of_chartMonomialProperties Λ (chartMonomialProperties Λ)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
