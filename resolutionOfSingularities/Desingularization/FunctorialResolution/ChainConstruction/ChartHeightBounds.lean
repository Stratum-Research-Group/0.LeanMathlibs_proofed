import Desingularization.FunctorialResolution.ChainConstruction.AwayIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.ValuativeIdealBounds

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {t : R}
  {Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop} {A₁ : Type u} [CommRing A₁]
  [Algebra k A₁] {t₁ : A₁} {JS : Ideal A₁} {N : ℕ} {u : R} {u₁ : A₁}
  {Φ : Localization.Away u ≃+* Localization.Away u₁}

lemma height_pos_of_ne_zero {κ : Type u} [Field κ] {x : HahnRing κ} (hx : x ≠ 0) : 0 < hahnNorm x := by
  rw [hahnNorm_of_ne_zero hx]
  exact Real.exp_pos _

lemma exists_point_norm_bound_on_chart (hC : IsValuativeChart t Bd t₁ JS N u u₁ Φ) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (y : Localization.Away u₁ →+* HahnRing κ)
    (hyk : ∀ c : k, y (algebraMap A₁ _ (algebraMap k A₁ c)) = algebraMap k (HahnRing κ) c)
    (h0 : 0 < hahnNorm (y (algebraMap A₁ _ t₁))) (h1 : hahnNorm (y (algebraMap A₁ _ t₁)) < 1) :
    ∃ (η : R →ₐ[k] HahnRing κ) (r : ℝ), (∀ a, η a = y (Φ (algebraMap R _ a))) ∧ Bd κ η r ∧
      r = sSup ((fun s => hahnNorm (y (algebraMap A₁ (Localization.Away u₁) s))) '' (JS : Set A₁)) := by
  obtain ⟨-, -, -, -, hk, ht, -, -, hB⟩ := hC
  let g : R →+* HahnRing κ := (y.comp Φ.toRingHom).comp (algebraMap R (Localization.Away u))
  have hg : ∀ a, g a = y (Φ (algebraMap R _ a)) := fun a => rfl
  let η : R →ₐ[k] HahnRing κ :=
    { toRingHom := g
      commutes' := fun c => by
        change g (algebraMap k R c) = _
        rw [hg, hk c]
        exact hyk c }
  let η₁ : A₁ →ₐ[k] HahnRing κ :=
    { toRingHom := y.comp (algebraMap A₁ (Localization.Away u₁))
      commutes' := fun c => hyk c }
  have hu : IsUnit (η u) :=
    (IsLocalization.Away.algebraMap_isUnit u).map (y.comp Φ.toRingHom)
  have hlift : IsLocalization.Away.lift u hu = y.comp Φ.toRingHom :=
    IsLocalization.ringHom_ext (Submonoid.powers u)
      (by rw [IsLocalization.Away.lift_comp])
  have hcompat : ∀ a : A₁, η₁ a =
      IsLocalization.Away.lift u hu (Φ.symm (algebraMap A₁ (Localization.Away u₁) a)) := by
    intro a
    rw [hlift]
    change y _ = y (Φ (Φ.symm _))
    rw [RingEquiv.apply_symm_apply]
  have hηt : η t = y (algebraMap A₁ _ t₁) := by
    change g t = _
    rw [hg, ht]
  obtain ⟨r, hr, hrJS⟩ := hB κ hκ η η₁ hu hcompat (hηt ▸ h0) (hηt ▸ h1)
  refine ⟨η, r, fun a => rfl, hr, ?_⟩
  rw [← hrJS, setNorm.eq_1]
  rfl

lemma height_map_le_sSup {κ : Type u} [Field κ] (y : Localization.Away u₁ →+* HahnRing κ) :
    ∀ x ∈ JS.map (algebraMap A₁ (Localization.Away u₁)),
      hahnNorm (y x) ≤ sSup ((fun s => hahnNorm (y (algebraMap A₁ (Localization.Away u₁) s))) '' (JS : Set A₁)) := by
  intro x hx
  set S := (fun s => hahnNorm (y (algebraMap A₁ (Localization.Away u₁) s))) '' (JS : Set A₁) with hS
  have hbdd : BddAbove S := ⟨1, by rintro _ ⟨s, -, rfl⟩; exact hahnNorm_le_one _⟩
  have hmem : ∀ s ∈ JS, hahnNorm (y (algebraMap A₁ (Localization.Away u₁) s)) ≤ sSup S :=
    fun s hs => le_csSup hbdd ⟨s, hs, rfl⟩
  have hnn : 0 ≤ sSup S := by
    have := hmem 0 JS.zero_mem
    rwa [map_zero, map_zero, hahnNorm_zero] at this
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hs, rfl⟩ := hz
    exact hmem s hs
  | zero => rw [map_zero, hahnNorm_zero]; exact hnn
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (hahnNorm_add_le_max _ _).trans (max_le ha hb)
  | smul c a _ ha =>
    rw [smul_eq_mul, map_mul, hahnNorm_mul]
    calc hahnNorm (y c) * hahnNorm (y a) ≤ 1 * sSup S :=
          mul_le_mul (hahnNorm_le_one _) ha (hahnNorm_nonneg _) zero_le_one
      _ = sSup S := one_mul _

lemma valuationIdeal_map_le_integralClosure (hC : IsValuativeChart t Bd t₁ JS N u u₁ Φ) {f : R} (hf : f ∈ boundedValuationSet t Bd) :
    Φ (algebraMap R _ f) ∈ integralClosureOfIdeal (JS.map (algebraMap A₁ (Localization.Away u₁))) := by
  have hC' := hC
  obtain ⟨hNoeth, -, hFT, ht₁, -, ht, hN, -, -⟩ := hC'
  haveI : IsNoetherianRing (Localization.Away u₁) :=
    IsLocalization.isNoetherianRing (Submonoid.powers u₁) _ hNoeth
  haveI := IsLocalization.Away.finitePresentation (R := A₁) (S := Localization.Away u₁) u₁
  have hFTP : Algebra.FiniteType k (Localization.Away u₁) :=
    Algebra.FiniteType.trans hFT inferInstance
  set z := Φ (algebraMap R (Localization.Away u) f) with hz
  set bb := JS.map (algebraMap A₁ (Localization.Away u₁)) with hbb
  have key := subset_integralClosureIdeal_of_norm_le (k := k)
    (algebraMap A₁ (Localization.Away u₁) t₁) (Ideal.span {z}) bb inferInstance hFTP
    (algebraMap_away_mem_nonZeroDivisors u₁ ht₁)
    ⟨N, by rw [← map_pow]; exact Ideal.mem_map_of_mem _ hN⟩ ?_
  · exact key (Ideal.subset_span rfl)
  intro κ _ _ hκ P
  have hbddbb : BddAbove ((fun a => hahnNorm (P.toAlgHom a)) '' (bb : Set (Localization.Away u₁))) :=
    ⟨1, by rintro _ ⟨s, -, rfl⟩; exact hahnNorm_le_one _⟩
  
  have hyk : ∀ c : k, P.toAlgHom.toRingHom (algebraMap A₁ _ (algebraMap k A₁ c)) =
      algebraMap k (HahnRing κ) c := by
    intro c
    rw [← IsScalarTower.algebraMap_apply]
    exact P.toAlgHom.commutes c
  obtain ⟨Py, hPy0, hPy1⟩ := P
  have h0 : 0 < hahnNorm (Py.toRingHom (algebraMap A₁ _ t₁)) := height_pos_of_ne_zero hPy0
  obtain ⟨η, r, hη, hr, hrS⟩ :=
    exists_point_norm_bound_on_chart hC hκ Py.toRingHom hyk h0 hPy1
  have hηt : η t = Py (algebraMap A₁ _ t₁) := by
    rw [hη, ht]; rfl
  have hfle : hahnNorm (η f) ≤ r := by
    rw [boundedValuationSet.eq_1] at hf
    exact hf κ hκ η (hηt ▸ h0) (hηt ▸ hPy1) r hr
  have hzle : hahnNorm (Py z) ≤ supNorm ⟨Py, hPy0, hPy1⟩ (bb : Set (Localization.Away u₁)) := by
    rw [supNorm.eq_1]
    have : hahnNorm (Py z) = hahnNorm (η f) := by rw [hη]; rfl
    rw [this]
    refine hfle.trans (hrS ▸ csSup_le_csSup hbddbb ⟨_, 0, JS.zero_mem, rfl⟩ ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, Ideal.mem_map_of_mem _ hs, rfl⟩
  rw [supNorm.eq_1]
  refine csSup_le ⟨_, 0, Ideal.zero_mem _, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  show hahnNorm (Py (c * z)) ≤ _
  rw [map_mul, hahnNorm_mul]
  refine (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans ?_
  exact hzle

end Desingularization.FunctorialResolution.ChainConstruction
