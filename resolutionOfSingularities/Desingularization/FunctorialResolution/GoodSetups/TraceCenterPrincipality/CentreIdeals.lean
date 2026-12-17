import Desingularization.FunctorialResolution.ChartRegularity.ChartMaps
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ChartInjectivity
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.DivisionSteps
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.CentreIdeals
universe u

section

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.traceCenterIdeal_map_chart (𝔞 IS I : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A) (m : ℕ)
    (hm : ∀ f ∈ 𝔞, Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) f} ^ m *
      _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) IS 𝔡 I ≤
        (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I 𝔡 m).map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))) :
    ∀ a ∈ 𝔞, (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I 𝔡 m).map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) =
      Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) a} ^ m *
        _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) IS 𝔡 I := fun a ha =>
  le_antisymm (Ideal.map_le_iff_le_comap.mpr (iInf₂_le a ha)) (hm a ha)

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.exists_trace_center_of_regular_off_center [IsNoetherianRing A] (𝔞 IS I : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A) (d m : ℕ) (𝔧 : Ideal A)
    (h𝔞0 : 𝔞 ≠ ⊥) (hIS0 : IS ≠ ⊥) (hGO : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔞 IS 𝔡 d)
    (hIP : ∀ f ∈ 𝔞, ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)) [𝔓.IsPrime],
      ¬ (IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)) ≤ 𝔓) →
      ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔓), I.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {g})
    (hCP : ∀ a ∈ 𝔞, 𝔧.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) =
      Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) a} ^ m *
        _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) IS 𝔡 I)
    (hIcl : _root_.Desingularization.FunctorialResolution.GoodSetups.IntegralClosureDetectedByCharts.{u}) :
    (∃ x ∈ 𝔧, x ∈ nonZeroDivisors A) ∧
      (∀ a ∈ 𝔞, ∀ (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) [𝔮.IsPrime],
        ¬ (IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) ≤ 𝔮) →
        ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔮), 𝔧.map (algebraMap A (Localization.AtPrime 𝔮)) =
          Ideal.span {g}) ∧
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) 𝔞 ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) IS ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) I ∧ (∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) (𝔡 D)) ∧
      (∃ N e : ℕ, (↑(𝔞 ^ N * IS ^ e) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 * 𝔧) ∧
        (↑(𝔞 * 𝔧) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * IS)) := by
  obtain ⟨f₀, hf₀, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞0
  have hf₀K : algebraMap A (FractionRing A) f₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf₀0
  haveI : IsDomain (Localization.Away (algebraMap A (FractionRing A) f₀)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀K)
  have hbotIS : ¬ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f₀)) ≤ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIS0
    intro hle
    have h0 := hle (Ideal.mem_map_of_mem _ hx)
    rw [Ideal.mem_bot, ← map_zero (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f₀))] at h0
    exact hx0 (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_injective 𝔞 hf₀K h0)
  have hD0 : ∀ D, 𝔡 D ≠ ⊥ := fun D => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ne_bot_of_isMonomialRegular 𝔞 h𝔞0 𝔡 d hf₀K (hGO f₀ hf₀ ⊥ hbotIS) D
  have hM : ∀ a ∈ 𝔞, ∀ (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) [𝔮.IsPrime],
      ¬ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) ≤ 𝔮 →
      ∀ J ∈ ({I} ∪ Set.range 𝔡 : Set (Ideal A)),
        ∃ g : Localization.AtPrime 𝔮, g ≠ 0 ∧ J.map (algebraMap A (Localization.AtPrime 𝔮)) = Ideal.span {g} := by
    intro a ha 𝔮 _ h𝔮 J hJ
    have : IsDomain (Localization.AtPrime 𝔮) := by
      have ha0 := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_chart_ne_zero 𝔞 𝔮
      haveI : IsDomain (Localization.Away (algebraMap A (FractionRing A) a)) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
      exact IsLocalization.isDomain_of_atPrime _ 𝔮
    rcases hJ with hJ | ⟨D, rfl⟩
    · rw [Set.mem_singleton_iff] at hJ
      subst hJ
      obtain ⟨g, hg, hgJ⟩ := hIP a ha 𝔮 h𝔮
      exact ⟨g, nonZeroDivisors.ne_zero hg, hgJ⟩
    · obtain ⟨-, a', l, -, -, -, h𝔡, -⟩ := hGO a ha 𝔮 h𝔮
      exact ⟨_, _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.ne_zero_of_map_eq_span (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.algebraMap_localization_injective 𝔞 𝔮) (hD0 D) (h𝔡 D), h𝔡 D⟩
  have hoff : ∀ a ∈ 𝔞, ∀ (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) [𝔮.IsPrime],
      ¬ (IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) ≤ 𝔮) →
      ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔮), 𝔧.map (algebraMap A (Localization.AtPrime 𝔮)) =
        Ideal.span {g} := fun a ha 𝔮 _ h𝔮 =>
    _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.regularOffCenter_mul_of_principal 𝔞 𝔧 IS I 𝔡 m (hCP a ha) 𝔮 h𝔮 (hM a ha 𝔮 h𝔮)
  have h𝔧0 : 𝔧 ≠ ⊥ := by
    intro hbot
    obtain ⟨g, hg, hg𝔧⟩ := hoff f₀ hf₀ ⊥ hbotIS
    rw [hbot, Ideal.map_bot, eq_comm, Ideal.span_singleton_eq_bot] at hg𝔧
    exact nonZeroDivisors.ne_zero hg hg𝔧
  obtain ⟨n, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian 𝔞)
  have hc𝔞 : ∀ i, c i ∈ 𝔞 := fun i => hc ▸ Submodule.subset_span (Set.mem_range_self i)
  have hpow : ∀ i, ∃ e : ℕ, IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i))) ^ e ≤
      _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i)) IS 𝔡 I := by
    intro i
    by_cases hci : algebraMap A (FractionRing A) (c i) = 0
    · have hL : Subsingleton (Localization.Away (algebraMap A (FractionRing A) (c i))) :=
        IsLocalization.subsingleton (M := Submonoid.powers (algebraMap A (FractionRing A) (c i)))
          ⟨1, by simp [hci]⟩
      haveI : Subsingleton (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i)) :=
        ⟨fun x y => Subtype.ext (hL.elim _ _)⟩
      exact ⟨0, fun x _ => Subsingleton.elim x 0 ▸ Submodule.zero_mem _⟩
    · haveI : IsDomain (Localization.Away (algebraMap A (FractionRing A) (c i))) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hci)
      exact _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.exists_pow_le_traceProductIdeal _ _ 𝔡 fun 𝔮 _ h𝔮 => hM (c i) (hc𝔞 i) 𝔮 h𝔮
  choose e he using hpow
  have hcm : ∀ i, 𝔞.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i))) =
      Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i)) (c i)} := fun i =>
    _root_.Desingularization.FunctorialResolution.ChartRegularity.map_chart_eq_span 𝔞 (c i) (hc𝔞 i)
  have hsand : ∃ N e : ℕ, (↑(𝔞 ^ N * IS ^ e) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 * 𝔧) ∧
      (↑(𝔞 * 𝔧) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * IS) := by
    refine ⟨m + 1, ∑ i, e i, fun x hx => hIcl _ 𝔞 _ c hc h𝔞0 x fun i => ?_,
      fun x hx => hIcl _ 𝔞 _ c hc h𝔞0 x fun i => ?_⟩
    · have hle : (𝔞 ^ (m + 1) * IS ^ (∑ i, e i)).map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i))) ≤
          (𝔞 * 𝔧).map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i))) := by
        rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hcm, hCP _ (hc𝔞 i), pow_succ', mul_assoc]
        exact Ideal.mul_mono_right (Ideal.mul_mono_right ((Ideal.pow_le_pow_right
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans (he i)))
      exact hle (Ideal.mem_map_of_mem _ hx)
    · have hle : (𝔞 * 𝔧).map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i))) ≤
          (𝔞 ^ (m + 1) * IS).map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i))) := by
        rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_pow, hcm, hCP _ (hc𝔞 i), pow_succ', mul_assoc]
        exact Ideal.mul_mono_right (Ideal.mul_mono_right
          (by unfold _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal; exact Ideal.mul_le_left.trans Ideal.mul_le_left))
      exact hle (Ideal.mem_map_of_mem _ hx)
  have hP := fun {f : A} (hf : f ∈ 𝔞 * 𝔧) (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) (𝔞 * 𝔧) f))
    (_ : 𝔓.IsPrime) => _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.locally_principal_of_chart_principal 𝔞 𝔧 IS I 𝔡 m hCP hf 𝔓
  obtain ⟨x₀, hx₀, hx₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔧0
  exact ⟨⟨x₀, hx₀, mem_nonZeroDivisors_of_ne_zero hx₀0⟩, hoff, fun f hf 𝔓 _ => (hP hf 𝔓 inferInstance).1,
    fun f hf 𝔓 _ => (hP hf 𝔓 inferInstance).2 _ (Set.mem_union_left _ (Set.mem_insert _ _)),
    fun f hf 𝔓 _ => (hP hf 𝔓 inferInstance).2 _ (Set.mem_union_left _ (Set.mem_insert_of_mem _ rfl)),
    fun D f hf 𝔓 _ => (hP hf 𝔓 inferInstance).2 _ (Set.mem_union_right _ ⟨D, rfl⟩), hsand⟩

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.CentreIdeals
