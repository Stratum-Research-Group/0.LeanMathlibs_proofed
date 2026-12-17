import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.PointsOnCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.NormalizedBlowupChartExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift
universe u

theorem exists_ringHom_comp_eq_of_injective {X Y Z : Type*} [CommRing X] [CommRing Y] [CommRing Z] (f : X →+* Z) (μ : Y →+* Z)
    (hμ : Function.Injective μ) (h : ∀ x, f x ∈ μ.range) : ∃ g : X →+* Y, ∀ x, μ (g x) = f x := by
  let e := RingEquiv.ofBijective μ.rangeRestrict ⟨fun a b h => hμ (congrArg Subtype.val h), μ.rangeRestrict_surjective⟩
  exact ⟨e.symm.toRingHom.comp (f.codRestrict _ h), fun x => congrArg Subtype.val (e.apply_symm_apply ⟨f x, h x⟩)⟩

theorem exists_mem_iSup_eq_and_le {α : Type*} (T : Finset α) (hT : T.Nonempty) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∃ f ∈ T, ⨆ x ∈ T, g x = g f ∧ ∀ x ∈ T, g x ≤ g f := by
  obtain ⟨f, hf, hm⟩ := T.exists_max_image g hT
  have h1 : ∀ x, ⨆ _ : x ∈ T, g x ≤ g f := fun x => Real.iSup_le (fun h => hm x h) (hg f)
  exact ⟨f, hf, le_antisymm (Real.iSup_le h1 (hg f))
    (le_ciSup_of_le ⟨g f, by rintro _ ⟨x, rfl⟩; exact h1 x⟩ f (by rw [ciSup_pos hf])), hm⟩

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_normalizedBlowupChart (R : Subalgebra k K) (T : Set K) (s : K) : R ≤ normalizedBlowupChart R T s := fun x hx => Algebra.subset_adjoin
  (isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ : Algebra.adjoin k _)))

theorem exists_ringHom_normalizedBlowupChart_extend (hb : ChartAxioms k) {R : Subalgebra k K} (hR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R) {T : Set K} (hT : T ⊆ R) {f₁ : K} (h₁ : f₁ ∈ T)
    {D : Type u} [CommRing D] [IsDomain D] [IsIntegrallyClosed D] (ψ : R →+* D) (h0 : ψ ⟨f₁, hT h₁⟩ ≠ 0)
    (hd : ∀ f (h : f ∈ T), ψ ⟨f₁, hT h₁⟩ ∣ ψ ⟨f, hT h⟩) :
    ∃ ρ : normalizedBlowupChart R T f₁ →+* D, ∀ a : R, ρ (Subalgebra.inclusion (le_normalizedBlowupChart R T f₁) a) = ψ a := by
  have hq := RingHom.ker_isPrime ψ
  set Rq := localizationAt R (RingHom.ker ψ)
  have hle : R ≤ Rq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ _
  let _ : Algebra R Rq := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsLocalization.AtPrime Rq (RingHom.ker ψ) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hq hle
  have hinj := IsFractionRing.injective D (FractionRing D)
  have hu : ∀ y : (RingHom.ker ψ).primeCompl, IsUnit (((algebraMap D (FractionRing D)).comp ψ) y) := fun y =>
    isUnit_iff_ne_zero.2 fun h => y.2 (hinj (h.trans (map_zero _).symm))
  let E : Rq →+* FractionRing D := IsLocalization.lift (M := (RingHom.ker ψ).primeCompl) hu
  have hE : ∀ (a : R) h, E ⟨a, h⟩ = algebraMap _ _ (ψ a) := fun a h => IsLocalization.lift_eq hu a
  have hsu : IsUnitIn Rq f₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.isUnitIn_localizationAt (b := ⟨f₁, hT h₁⟩) h0
  let P : Subalgebra k K :=
    { carrier := {x | ∃ h : x ∈ Rq, E ⟨x, h⟩ ∈ (algebraMap D (FractionRing D)).range}
      mul_mem' := fun {x y} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨Rq.mul_mem hx hy, by
        rw [show (⟨x * y, _⟩ : Rq) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]; exact mul_mem hx' hy'⟩
      add_mem' := fun {x y} ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨Rq.add_mem hx hy, by
        rw [show (⟨x + y, _⟩ : Rq) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]; exact add_mem hx' hy'⟩
      algebraMap_mem' := fun c => ⟨Rq.algebraMap_mem c, ψ (algebraMap k R c), (hE (algebraMap k R c) _).symm⟩ }
  have hP : P ≤ Rq := fun x hx => hx.1
  have h1 : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / f₁) '' T) ≤ P := Algebra.adjoin_le (by
    rintro x (h | ⟨f, hf, rfl⟩)
    · exact ⟨hle h, _, (hE ⟨x, h⟩ _).symm⟩
    · have hm : f / f₁ ∈ Rq := by rw [div_eq_mul_inv]; exact Rq.mul_mem (hle (hT hf)) hsu.2.2
      obtain ⟨c, hc⟩ := hd f hf
      refine ⟨hm, c, mul_left_cancel₀ (fun h => h0 (hinj (h.trans (map_zero _).symm))) ?_⟩
      rw [← map_mul, ← hc, ← hE _ (hle (hT hf)), ← hE _ (hle (hT h₁)), ← map_mul]
      congr 1; exact Subtype.ext (mul_div_cancel₀ f hsu.2.1).symm)
  obtain ⟨g, hg⟩ := exists_ringHom_comp_eq_of_injective (E.comp (Subalgebra.inclusion hP).toRingHom) _ hinj fun x => x.2.2
  have h2 : normalizedBlowupChart R T f₁ ≤ P := Algebra.adjoin_le fun x hx => by
    have hx' : IsIntegral P x := by
      let _ := (Subalgebra.inclusion h1).toRingHom.toAlgebra
      have : IsScalarTower (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / f₁) '' T)) P K := .of_algebraMap_eq fun _ => rfl
      exact IsIntegral.tower_top (R := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / f₁) '' T)) hx
    let _ := (Subalgebra.inclusion hP).toRingHom.toAlgebra
    have : IsScalarTower P Rq K := .of_algebraMap_eq fun _ => rfl
    have hxq : x ∈ Rq := (hb.pt ⟨R, hR, _, hq, rfl⟩).2.1 x hx'.tower_top
    have h3 : IsIntegral P (⟨x, hxq⟩ : Rq) := (isIntegral_algebraMap_iff (A := Rq) (B := K)).1 hx'
    exact ⟨hxq, IsIntegrallyClosed.isIntegral_iff.1 (h3.map_of_comp_eq g E (RingHom.ext hg))⟩
  exact ⟨g.comp (Subalgebra.inclusion h2).toRingHom, fun a => hinj ((hg _).trans (hE a _))⟩

omit [FaithfulSMul k K] in
theorem exists_ringHom_extend_of_isUnit {R R₁ : Subalgebra k K} (hle : R ≤ R₁) (hfg : R₁.FG) {B : Type u} [CommRing B] [IsNoetherianRing B]
    (z : Ideal B) [z.IsPrime] (ψ : R →+* B) (ρz : R₁ →+* Localization.AtPrime z)
    (h : ∀ a, ρz (Subalgebra.inclusion hle a) = algebraMap B _ (ψ a)) :
    ∃ s ∉ z, ∀ (D : Type u) [CommRing D] (θ : B →+* D), IsUnit (θ s) →
      ∃ ρ : R₁ →+* D, ∀ a, ρ (Subalgebra.inclusion hle a) = θ (ψ a) := by
  classical
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (RingHom.ker (algebraMap B (Localization.AtPrime z))) :)
  choose m hm using fun x : G => (IsLocalization.map_eq_zero_iff z.primeCompl (Localization.AtPrime z) x.1).1
    (hG.le (Ideal.subset_span x.2))
  obtain ⟨σ, hσ⟩ := (Subalgebra.fg_top R₁).2 hfg
  choose b hb using fun x : σ => IsLocalization.surj z.primeCompl (ρz x)
  let s : z.primeCompl := (∏ x, m x) * ∏ x, (b x).2
  have hs : IsUnit (algebraMap B (Localization.AtPrime z) s) := IsLocalization.map_units _ s
  let μ : Localization.Away (s : B) →+* Localization.AtPrime z := IsLocalization.Away.lift (s : B) hs
  have hμ : ∀ x, μ (algebraMap B _ x) = algebraMap B _ x := IsLocalization.Away.lift_eq _ hs
  have hk : ∀ x ∈ RingHom.ker (algebraMap B (Localization.AtPrime z)), (s : B) * x = 0 := fun x hx => by
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ ⟨x, hx⟩)
      simp only [s, hc, Submonoid.coe_mul]
      linear_combination (c * (∏ x, (b x).2 : z.primeCompl) : B) * hm ⟨x, hx⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have hinj : Function.Injective μ := (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨⟨x, t⟩, e⟩ := IsLocalization.surj (Submonoid.powers (s : B)) y
    have h1 := congrArg μ e
    rw [map_mul, hy, zero_mul, hμ] at h1
    have h2 : algebraMap B (Localization.Away (s : B)) x = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (s : B)) _ _).2 ⟨⟨s, 1, pow_one _⟩, hk x h1.symm⟩
    exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (e.trans h2)
  obtain ⟨g, hg⟩ := exists_ringHom_comp_eq_of_injective ρz μ hinj fun x => by
    have hx : x ∈ Algebra.adjoin k (σ : Set R₁) := hσ ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x => (b x).2) (Finset.mem_univ ⟨x, hx⟩)
      obtain ⟨i, hi⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (s : B)) (s : B)).exists_right_inv
      refine ⟨algebraMap B _ ((b ⟨x, hx⟩).1 * c * (∏ x, m x : z.primeCompl)) * i, hs.mul_right_cancel ?_⟩
      rw [map_mul, mul_assoc, ← hμ (s : B), ← map_mul, mul_comm i, hi, map_one, mul_one, hμ, hμ, map_mul, map_mul,
        ← hb ⟨x, hx⟩]
      simp only [s, hc, Submonoid.coe_mul, map_mul]; ring
    | algebraMap c => exact ⟨_, (hμ _).trans ((h (algebraMap k R c)).symm.trans (congrArg ρz (AlgHom.commutes _ c)))⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨s, s.2, fun D _ θ hθ => ⟨(IsLocalization.Away.lift (s : B) hθ).comp g, fun a => ?_⟩⟩
  rw [RingHom.comp_apply, show g (Subalgebra.inclusion hle a) = algebraMap B _ (ψ a) from hinj (by rw [hg, h, hμ]),
    IsLocalization.Away.lift_eq]

theorem le_of_mem_spec_of_isUnitIn (hb : ChartAxioms k) {A₁ R R' : Subalgebra k K} (h : R ∈ spec A₁) (h' : R' ∈ spec A₁)
    (e : ∀ a : A₁, ¬ IsUnitIn R a → ¬ IsUnitIn R' a) : R' ≤ R := by
  obtain ⟨-, hle, -⟩ := hb.spec_iff.1 h
  obtain ⟨-, -, hl⟩ := hb.spec_iff.1 h'
  intro x hx
  obtain ⟨a, ha, b, hb', hu, rfl⟩ := hl x hx
  have : IsUnitIn R b := by_contra fun hn => e ⟨b, hb'⟩ hn hu
  rw [div_eq_mul_inv]; exact R.mul_mem (hle ha) this.2.2

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem exists_isPrime_mem_iff_normAt_lt_one {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j : S →+* WittVector p O} (hj : LiesOnChart V C j) :
    ∃ z : Ideal S, z.IsPrime ∧ ∀ s, s ∈ z ↔ normAt V C j s < 1 := by
  obtain ⟨-, hmul, hadd, -, h0, h1, -, -, -, hu, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation_wittVector
  refine ⟨{ carrier := {s | normAt V C j s < 1}
            add_mem' := fun {a b} ha hb => by
              show untiltNorm V _ (j (a + b)) < 1
              rw [map_add]; exact (hadd _ _).trans_lt (max_lt ha hb)
            zero_mem' := by
              show untiltNorm V _ (j 0) < 1
              rw [map_zero, (h0 0).2 (zero_mem _)]; exact zero_lt_one
            smul_mem' := fun c x hx => by
              show untiltNorm V _ (j (c * x)) < 1
              rw [map_mul, hmul]; exact mul_lt_one_of_nonneg_of_lt_one_right (h1 _) zero_le hx }, ⟨fun h => ?_, fun {a b} h => ?_⟩,
    fun _ => Iff.rfl⟩
  · have : untiltNorm V _ (j 1) < 1 := (Ideal.eq_top_iff_one _).1 h
    rw [map_one, hu 1 isUnit_one] at this; exact lt_irrefl _ this
  · have h' : untiltNorm V _ (j (a * b)) < 1 := h
    rw [map_mul, hmul] at h'
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.1 hn
    rw [le_antisymm (h1 _) (not_lt.1 ha), le_antisymm (h1 _) (not_lt.1 hb), mul_one] at h'
    exact lt_irrefl _ h'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.NormalizedBlowupChartExtension
