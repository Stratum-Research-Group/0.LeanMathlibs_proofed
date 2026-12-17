import Desingularization.FunctorialResolution.Composition.ComposableNormalizedBlowups
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.Composition

theorem germ_ne_zero_of_mem_nonZeroDivisors {X : Scheme.{u}} (V : X.affineOpens) {e : Γ(X, V.1)}
    (he : e ∈ nonZeroDivisors Γ(X, V.1)) (y : X) (hy : y ∈ V.1) :
    X.presheaf.germ V.1 y hy e ≠ 0 := by
  intro h0
  have hloc := V.2.isLocalization_stalk ⟨y, hy⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : V.1)
  have h' : algebraMap Γ(X, V.1) (X.presheaf.stalk y) e = 0 := h0
  obtain ⟨⟨m, hm⟩, hme⟩ := (IsLocalization.map_eq_zero_iff
    (V.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl _ e).1 h'
  exact hm (by rw [mem_nonZeroDivisors_iff_right.mp he m hme]; exact Ideal.zero_mem _)

set_option backward.isDefEq.respectTransparency.types false in
theorem stalkMap_injective_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [IsIso (f ∣_ U)]
    (x : X) (hx : x ∈ f ⁻¹ᵁ U) : Function.Injective (f.stalkMap x).hom := by
  have h1 : IsIso ((f ∣_ U).stalkMap (⟨x, hx⟩ : (f ⁻¹ᵁ U : X.Opens))) := inferInstance
  have h2 : IsIso (f.stalkMap x) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap f U ⟨x, hx⟩)).1 h1
  exact (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.injective

theorem dense_compl_support_of_isEffectiveCartier {X : Scheme.{u}} {E : X.IdealSheafData} (hE : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor E) :
    Dense ((E.support : Set X)ᶜ) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨x, hxO⟩
  obtain ⟨V, e, hxV, he, hEV⟩ := hE x
  obtain ⟨h, hhO, hxh⟩ := V.2.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨x, hxO⟩ hxV
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hbot : X.basicOpen (h * e) = ⊥ := by
    rw [Scheme.basicOpen_mul]
    ext z
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, TopologicalSpace.Opens.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hzh hze
    have hzV : z ∈ V.1 := X.basicOpen_le h hzh
    have hzO : z ∈ O := hhO hzh
    have hz : z ∉ E.support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hEV]
      simp only [Scheme.mem_zeroLocus_iff, not_forall, not_not]
      exact ⟨e, Ideal.subset_span rfl, hze⟩
    exact Set.eq_empty_iff_forall_notMem.mp hne z ⟨hzO, hz⟩
  obtain ⟨n, hn⟩ := (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact V.2.isCompact _).2 hbot
  rw [mul_pow] at hn
  have hh : h ^ n = 0 := mem_nonZeroDivisors_iff_right.mp (pow_mem he n) _ hn
  have : X.basicOpen (h ^ n) = ⊥ := by rw [hh, Scheme.basicOpen_zero]
  rcases n with _ | n
  · simp at hh
    exact absurd hh (by
      intro h10
      have : X.basicOpen (1 : Γ(X, V.1)) = ⊥ := by rw [h10, Scheme.basicOpen_zero]
      rw [Scheme.basicOpen_of_isUnit _ isUnit_one] at this
      exact (this ▸ hxV : x ∈ (⊥ : X.Opens)))
  · rw [Scheme.basicOpen_pow X h (Nat.succ_pos n)] at this
    exact (this ▸ hxh : x ∈ (⊥ : X.Opens))

theorem eq_zero_of_germ_eq_zero {T : Scheme.{u}} (U : T.Opens) (g : Γ(T, U))
    (h : ∀ y (hy : y ∈ U), T.presheaf.germ U y hy g = 0) : g = 0 :=
  TopCat.Presheaf.section_ext T.sheaf U g 0 (fun y hy => by rw [map_zero]; exact h y hy)

theorem germ_appLE {S T : Scheme.{u}} (f : T ⟶ S) (V : S.Opens) (U : T.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
    (y : T) (hy : y ∈ U) (s : Γ(S, V)) :
    T.presheaf.germ U y hy (f.appLE V U hUV s) =
      f.stalkMap y (S.presheaf.germ V (f y) (show f y ∈ V from hUV hy) s) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

theorem isEffectiveCartier_comap_of_dense_injective {S T : Scheme.{u}} (f : T ⟶ S) {E : S.IdealSheafData} (hE : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor E)
    (hdom : ∀ t : T, IsDomain (T.presheaf.stalk t))
    (hinj : Dense {t : T | Function.Injective (f.stalkMap t).hom}) : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (E.comap f) := by
  intro x
  obtain ⟨V, e, hxV, he, hEV⟩ := hE (f x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ f ⁻¹ᵁ V.1 from hxV) (f ⁻¹ᵁ V.1).2
  replace hUV : U ≤ f ⁻¹ᵁ V.1 := hUV
  refine ⟨⟨U, hU⟩, f.appLE V.1 U hUV e, hxU, ?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro g hg
    refine eq_zero_of_germ_eq_zero U g (fun y hy => ?_)
    have hmul := congrArg (T.presheaf.germ U y hy) hg
    rw [map_mul, map_zero] at hmul
    rcases mul_eq_zero.1 hmul with h | h
    · exact h
    · exfalso
      obtain ⟨W, hyW, iU, iV, hW0⟩ :=
        T.presheaf.germ_eq y hy hy (f.appLE V.1 U hUV e) 0 (by rw [h, map_zero])
      obtain ⟨t, htW, htinj⟩ := hinj.inter_open_nonempty (W : Set T) W.2 ⟨y, hyW⟩
      have htU : t ∈ U := iU.le htW
      have h1 : T.presheaf.germ U t htU (f.appLE V.1 U hUV e) = 0 := by
        rw [← TopCat.Presheaf.germ_res_apply T.presheaf iU t htW, hW0, map_zero, map_zero]
      rw [germ_appLE] at h1
      exact germ_ne_zero_of_mem_nonZeroDivisors V he (f t) (hUV htU) (htinj (by rw [h1, map_zero]))
  · rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE E f V ⟨U, hU⟩ hUV, hEV, Ideal.map_span,
      Set.image_singleton]

theorem exists_generator_basicOpen_of_span {T : Scheme.{u}} (I : T.IdealSheafData) (V₀ : T.affineOpens) {f : Γ(T, V₀.1)}
    (hf : f ∈ nonZeroDivisors Γ(T, V₀.1)) (hI : I.ideal V₀ = Ideal.span {f}) (r : Γ(T, V₀.1))
    (W : T.affineOpens) (hW : W.1 = T.basicOpen r) :
    ∃ f' : Γ(T, W.1), f' ∈ nonZeroDivisors Γ(T, W.1) ∧ I.ideal W = Ideal.span {f'} := by
  obtain ⟨W, hWa⟩ := W
  obtain rfl : W = T.basicOpen r := hW
  have inst := V₀.2.isLocalization_basicOpen r
  refine ⟨algebraMap Γ(T, V₀.1) Γ(T, T.basicOpen r) f,
    IsLocalization.map_nonZeroDivisors_le (Submonoid.powers r) Γ(T, T.basicOpen r) ⟨f, hf, rfl⟩, ?_⟩
  have := I.map_ideal_basicOpen V₀ r
  rw [hI, Ideal.map_span, Set.image_singleton] at this
  exact this.symm

theorem isEffectiveCartier_top {T : Scheme.{u}} : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (⊤ : T.IdealSheafData) := by
  intro x
  obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem x
  exact ⟨U, 1, hU, Submonoid.one_mem _, by simp⟩

theorem isEffectiveCartier_mul {T : Scheme.{u}} {I J : T.IdealSheafData} (hI : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I)
    (hJ : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor J) : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I * J) := by
  intro x
  obtain ⟨U₁, f₁, hx₁, hf₁, hI₁⟩ := hI x
  obtain ⟨U₂, f₂, hx₂, hf₂, hJ₂⟩ := hJ x
  obtain ⟨r₁, r₂, hr, hxr⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 x ⟨hx₁, hx₂⟩
  obtain ⟨g₁, hg₁, hIg⟩ := exists_generator_basicOpen_of_span I U₁ hf₁ hI₁ r₁ (T.affineBasicOpen r₁) rfl
  obtain ⟨g₂, hg₂, hJg⟩ := exists_generator_basicOpen_of_span J U₂ hf₂ hJ₂ r₂ (T.affineBasicOpen r₁) hr
  refine ⟨T.affineBasicOpen r₁, g₁ * g₂, hxr, Submonoid.mul_mem _ hg₁ hg₂, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIg, hJg, Ideal.span_singleton_mul_span_singleton]

theorem isEffectiveCartier_pow {T : Scheme.{u}} {I : T.IdealSheafData} (hI : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I) (n : ℕ) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isEffectiveCartier_top
  | succ n ih => rw [pow_succ]; exact isEffectiveCartier_mul ih hI

theorem isEffectiveCartier_comap_of_isNormalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {I : S.IdealSheafData} (h : Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π I) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I.comap π) := by
  obtain ⟨B, b, ν, hb, rfl, -, hN, U, -, hiso, hpre⟩ := h
  rw [Scheme.IdealSheafData.comap_comp]
  exact isEffectiveCartier_comap_of_dense_injective ν hb.1 (fun t => (hN t).1)
    (hpre.mono fun t ht => stalkMap_injective_of_isIso_restrict ν U t ht)

end Desingularization.FunctorialResolution.Composition
