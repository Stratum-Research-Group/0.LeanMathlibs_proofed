import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.ChartGenerators
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.DivisionSteps
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.TraceIdealComparison
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ChartInjectivity
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_ne_zero (𝔞 : Ideal A) {f : A} (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)) [𝔓.IsPrime] :
    algebraMap A (FractionRing A) f ≠ 0 := by
  intro h0
  have hL : Subsingleton (Localization.Away (algebraMap A (FractionRing A) f)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (algebraMap A (FractionRing A) f)) ⟨1, by simp [h0]⟩
  have hC : (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) = 0 := Subtype.ext (hL.elim _ _)
  exact ‹𝔓.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr (hC ▸ 𝔓.zero_mem))

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_injective (𝔞 : Ideal A) {f : A} (hf0 : algebraMap A (FractionRing A) f ≠ 0) :
    Function.Injective (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)) := by
  intro x y h
  apply IsFractionRing.injective A (FractionRing A)
  rw [← (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 f hf0).commutes x, ← (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 f hf0).commutes y, h]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_localization_injective (𝔞 : Ideal A) {f : A} (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)) [𝔓.IsPrime] :
    Function.Injective (algebraMap A (Localization.AtPrime 𝔓)) := by
  have hf0 := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_ne_zero 𝔞 𝔓
  have : IsDomain (Localization.Away (algebraMap A (FractionRing A) f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  rw [IsScalarTower.algebraMap_eq A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) (Localization.AtPrime 𝔓)]
  exact (IsLocalization.injective _ 𝔓.primeCompl_le_nonZeroDivisors).comp (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_injective 𝔞 hf0)

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ne_zero_of_map_eq_span {R : Type u} [CommRing R] [Algebra A R] (hinj : Function.Injective (algebraMap A R))
    {J : Ideal A} (hJ : J ≠ ⊥) {g : R} (hg : J.map (algebraMap A R) = Ideal.span {g}) : g ≠ 0 := by
  rintro rfl
  apply hJ
  rw [eq_bot_iff]
  intro x hx
  have hx' : algebraMap A R x ∈ Ideal.span {(0 : R)} := hg ▸ Ideal.mem_map_of_mem _ hx
  rw [Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, ← map_zero (algebraMap A R)] at hx'
  exact (hinj hx').symm ▸ Submodule.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.map_traceProductIdeal_eq_top {B : Type u} [CommRing B] [IsDomain B] [Algebra A B] [IsNoetherianRing A]
    (IS I : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A) (𝔮 : Ideal B) [𝔮.IsPrime]
    (hIS : ¬ IS.map (algebraMap A B) ≤ 𝔮)
    (hM : ∀ J ∈ ({I} ∪ Set.range 𝔡 : Set (Ideal A)), ∃ g : Localization.AtPrime 𝔮, g ≠ 0 ∧
      J.map (algebraMap A (Localization.AtPrime 𝔮)) = Ideal.span {g}) :
    (_root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := B) IS 𝔡 I).map (algebraMap B (Localization.AtPrime 𝔮)) = ⊤ := by
  have htr : ∀ J ∈ ({I} ∪ Set.range 𝔡 : Set (Ideal A)),
      (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map (algebraMap A B))).map (algebraMap B (Localization.AtPrime 𝔮)) = ⊤ := by
    intro J hJ
    obtain ⟨g, hg0, hg⟩ := hM J hJ
    refine _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.map_localization_eq_top_of_not_le _ _ (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.traceIdeal_not_le_of_map_eq_span _ (Ideal.FG.map (IsNoetherian.noetherian J) _) 𝔮 hg0 ?_)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact hg
  rw [_root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal, Ideal.map_mul, Ideal.map_mul, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.map_localization_eq_top_of_not_le _ _ hIS,
    htr I (Set.mem_union_left _ rfl), show Ideal.map (algebraMap B (Localization.AtPrime 𝔮))
      (∏ D, _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal ((𝔡 D).map (algebraMap A B))) = ∏ D, Ideal.map (algebraMap B (Localization.AtPrime 𝔮))
        (_root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal ((𝔡 D).map (algebraMap A B))) from
      map_prod (Ideal.mapHom (algebraMap B (Localization.AtPrime 𝔮))) _ _,
    Finset.prod_eq_one fun D _ => (htr (𝔡 D) (Set.mem_union_right _ ⟨D, rfl⟩)).trans Ideal.one_eq_top.symm]
  simp

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.regularOffCenter_mul_of_principal [IsNoetherianRing A] (𝔞 𝔧 IS I : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A) (m : ℕ) {a : A}
    (ha : 𝔧.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) =
      Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) a} ^ m *
        _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) IS 𝔡 I)
    (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) [𝔮.IsPrime]
    (hIS : ¬ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) ≤ 𝔮)
    (hM : ∀ J ∈ ({I} ∪ Set.range 𝔡 : Set (Ideal A)), ∃ g : Localization.AtPrime 𝔮, g ≠ 0 ∧
      J.map (algebraMap A (Localization.AtPrime 𝔮)) = Ideal.span {g}) :
    ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔮),
      𝔧.map (algebraMap A (Localization.AtPrime 𝔮)) = Ideal.span {g} := by
  have hf0 := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_ne_zero 𝔞 𝔮
  have : IsDomain (Localization.Away (algebraMap A (FractionRing A) a)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have : IsDomain (Localization.AtPrime 𝔮) := IsLocalization.isDomain_of_atPrime _ 𝔮
  have ha0 : algebraMap A (Localization.AtPrime 𝔮) a ≠ 0 :=
    (map_ne_zero_iff _ (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_localization_injective 𝔞 𝔮)).mpr fun h => hf0 (by rw [h, map_zero])
  refine ⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero m ha0), ?_⟩
  rw [IsScalarTower.algebraMap_eq A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) (Localization.AtPrime 𝔮), ← Ideal.map_map,
    ha, Ideal.map_mul, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.map_traceProductIdeal_eq_top IS I 𝔡 𝔮 hIS hM, Ideal.mul_top, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_pow, ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.exists_pow_le_traceProductIdeal {B : Type u} [CommRing B] [IsDomain B] [Algebra A B] [IsNoetherianRing A]
    (IS I : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A)
    (hM : ∀ (𝔮 : Ideal B) [𝔮.IsPrime], ¬ IS.map (algebraMap A B) ≤ 𝔮 →
      ∀ J ∈ ({I} ∪ Set.range 𝔡 : Set (Ideal A)), ∃ g : Localization.AtPrime 𝔮, g ≠ 0 ∧
        J.map (algebraMap A (Localization.AtPrime 𝔮)) = Ideal.span {g}) :
    ∃ e : ℕ, IS.map (algebraMap A B) ^ e ≤ _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := B) IS 𝔡 I := by
  classical
  have hfg : (IS.map (algebraMap A B)).FG := Ideal.FG.map (IsNoetherian.noetherian IS) _
  have hrad : ∀ J ∈ ({I} ∪ Set.range 𝔡 : Set (Ideal A)),
      ∃ e : ℕ, IS.map (algebraMap A B) ^ e ≤ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (J.map (algebraMap A B)) := by
    intro J hJ
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ hfg
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hPp⟩ => ?_
    by_contra hle
    obtain ⟨g, hg0, hg⟩ := hM P hle J hJ
    refine _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.traceIdeal_not_le_of_map_eq_span _ (Ideal.FG.map (IsNoetherian.noetherian J) _) P hg0 ?_ hP
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    exact hg
  obtain ⟨eI, heI⟩ := hrad I (Set.mem_union_left _ rfl)
  choose e he using fun D => hrad (𝔡 D) (Set.mem_union_right _ ⟨D, rfl⟩)
  set E := eI + ∑ D, e D
  have hE : ∀ D, IS.map (algebraMap A B) ^ E ≤ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal ((𝔡 D).map (algebraMap A B)) := fun D =>
    (Ideal.pow_le_pow_right (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ D)))).trans
      (he D)
  have hEI : IS.map (algebraMap A B) ^ E ≤ _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (I.map (algebraMap A B)) :=
    (Ideal.pow_le_pow_right (Nat.le_add_right _ _)).trans heI
  refine ⟨1 + r * E + E, ?_⟩
  rw [pow_add, pow_add, pow_one, pow_mul', _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal]
  refine Ideal.mul_mono (Ideal.mul_mono le_rfl ?_) hEI
  calc (IS.map (algebraMap A B) ^ E) ^ r = ∏ _D : Fin r, IS.map (algebraMap A B) ^ E := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := Finset.prod_le_prod' fun D _ => hE D

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ne_bot_of_isMonomialRegular (𝔞 : Ideal A) (h𝔞 : 𝔞 ≠ ⊥) {r : ℕ} (𝔡 : Fin r → Ideal A) (d : ℕ) {f : A}
    (hf0 : algebraMap A (FractionRing A) f ≠ 0)
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)]
    (hG : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))) 𝔞 𝔡 d) (D : Fin r) :
    𝔡 D ≠ ⊥ := by
  have : IsDomain (Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))) :=
    IsLocalization.isDomain_of_atPrime (Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)))
      (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))
  have hinj : Function.Injective
      (algebraMap A (Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)))) := by
    rw [IsScalarTower.algebraMap_eq A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)
      (Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)))]
    exact (IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors
      (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)))).comp (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_injective 𝔞 hf0)
  obtain ⟨-, a, l, m, z, h𝔞a, h𝔡, -, hdim, σ, -, -⟩ := hG
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))) = ⊥ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))
      (Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))), Ideal.map_bot]
  have hfield : IsField (Localization.AtPrime (⊥ : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))) :=
    (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hmax
  have hm0 : m = 0 := by
    have h0 := ringKrullDim_eq_zero_of_isField hfield
    rw [h0] at hdim
    exact_mod_cast hdim.symm
  subst hm0
  have hl : IsUnit (l D) := by
    by_contra hnu
    exact (σ ⟨D, hnu⟩).elim0
  have ha0 : a ≠ 0 := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ne_zero_of_map_eq_span hinj h𝔞 h𝔞a
  intro hbot
  have h0 := h𝔡 D
  rw [hbot, Ideal.map_bot, eq_comm, Ideal.span_singleton_eq_bot] at h0
  exact mul_ne_zero (pow_ne_zero d ha0) hl.ne_zero h0

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ChartInjectivity
