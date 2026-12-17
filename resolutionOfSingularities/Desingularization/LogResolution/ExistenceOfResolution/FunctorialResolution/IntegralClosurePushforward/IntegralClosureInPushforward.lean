import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.LocalMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.IntegralClosureInPushforward
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.sections_ext_of_germ {X : Scheme.{u}} {V : X.Opens} (s t : Γ(X, V))
    (h : ∀ w (hw : w ∈ V), X.presheaf.germ V w hw s = X.presheaf.germ V w hw t) : s = t :=
  TopCat.Presheaf.section_ext X.sheaf V s t h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_map_of_locally_mem {W N : Scheme.{u}} (g : W ⟶ N) [QuasiCompact g] (M : W.IdealSheafData)
    (V : N.affineOpens) (x : Γ(N, V.1))
    (h : ∀ w ∈ g ⁻¹ᵁ V.1, ∃ (U : W.Opens) (hU : IsAffineOpen U) (e : U ≤ g ⁻¹ᵁ V.1), w ∈ U ∧
      (g.appLE V.1 U e).hom x ∈ M.ideal ⟨U, hU⟩) :
    x ∈ (M.map g).ideal V := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Hom.comp_app]
  change (M.subschemeι.app (g ⁻¹ᵁ V.1)).hom ((g.app V.1).hom x) = 0
  set ι := M.subschemeι
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.sections_ext_of_germ _ 0 (fun z hz => ?_)
  rw [map_zero]
  obtain ⟨U, hU, e, hwU, hmem⟩ := h (ι z) hz
  have hker : (ι.app U).hom ((g.appLE V.1 U e).hom x) = 0 := by
    rw [← RingHom.mem_ker, Scheme.IdealSheafData.ker_subschemeι_app M ⟨U, hU⟩]; exact hmem
  have e1 := ι.germ_stalkMap_apply (g ⁻¹ᵁ V.1) z hz ((g.app V.1).hom x)
  have e2 := ι.germ_stalkMap_apply U z hwU ((g.appLE V.1 U e).hom x)
  refine e1.symm.trans ?_
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply] at e2
  rw [e2]
  convert map_zero (M.subscheme.presheaf.germ (ι ⁻¹ᵁ U) z hwU).hom using 2
  exact hker

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_span_pow_of_integralOverIdeal_normal {W : Scheme.{u}} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) {U : W.Opens} (hU : IsAffineOpen U)
    {t : Γ(W, U)} (ht : t ∈ nonZeroDivisors Γ(W, U)) (d : ℕ) {y : Γ(W, U)}
    (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (Ideal.span {t} ^ d) y) : y ∈ Ideal.span {t} ^ d := by
  obtain ⟨m, c, hc, he⟩ := hy
  have hb : ∀ i, ∃ b : Γ(W, U), b * t ^ (d * i) = c i := by
    intro i
    have := hc i
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← pow_mul, Ideal.mem_span_singleton'] at this
    exact this
  choose b hbe using hb
  have he' : y ^ m + ∑ i ∈ Finset.range m, b (m - i) * t ^ (d * (m - i)) * y ^ i = 0 := by
    rw [← he]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hbe]
  obtain ⟨y', hy'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.dvd_of_integral_equation_of_normal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegrallyClosed_localization_sections_of_isNormalScheme hW hU) t ht y d m b he'
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  exact ⟨y', by rw [mul_comm]; exact hy'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_pushforward_of_integralOverIdeal {W N : Scheme.{u}} (g : W ⟶ N) [QuasiCompact g] (L : N.IdealSheafData) (d : ℕ)
    (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme W) (hec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (L.comap g))
    (V : N.affineOpens) {x : Γ(N, V.1)} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (L.ideal V ^ d) x) :
    x ∈ (((L.comap g) ^ d).map g).ideal V := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_map_of_locally_mem
  intro w hw
  obtain ⟨U₀, t₀, hwU₀, ht₀, hI₀⟩ := hec w
  obtain ⟨r, hrle, hwr⟩ := U₀.2.exists_basicOpen_le (V := g ⁻¹ᵁ V.1) ⟨w, hw⟩ hwU₀
  have hUa : IsAffineOpen (W.basicOpen r) := U₀.2.basicOpen r
  obtain ⟨t, ht, hIt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_ideal_eq_span_of_basicOpen (L.comap g) U₀ ht₀ hI₀ r ⟨_, hUa⟩ rfl
  refine ⟨W.basicOpen r, hUa, hrle, hwr, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hIt]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_span_pow_of_integralOverIdeal_normal hW hUa ht d
  rw [← hIt, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE L g V ⟨_, hUa⟩ hrle, ← Ideal.map_pow]
  exact hx.map _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.IntegralClosureInPushforward
