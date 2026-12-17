import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartSemistableRing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartFractionField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.StandardChart
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableChartLocalUniformization

set_option maxHeartbeats 3200000 in
theorem isEtale_chart (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) :
    HasEtaleChart k Ω w := by
  intro K S ⟨f, hinj, h0, hx, hy, hW⟩ ⟨θ, G, hG⟩
  have hf : coordImages S f := ⟨h0, hx, hy, hW⟩
  obtain ⟨GT, hGT, hGTm, hker⟩ := lift_minpoly hf hinj hG
  obtain ⟨⟨-, -, hG0, hG1, hR⟩, -⟩ := hG
  let P : StandardEtalePair (ChartSemistableRing S) := ⟨GT, hGTm, derivative GT, ⟨1, 0, 1, by simp⟩⟩
  letI : Algebra (ChartSemistableRing S) Ω := f.toRingHom.toAlgebra
  have aev : ∀ p : Polynomial (ChartSemistableRing S), aeval θ p = (p.map f.toRingHom).eval θ := fun p => by
    rw [aeval_def, eval_map]; rfl
  have hd : (derivative GT).map f.toRingHom = derivative G := by rw [← derivative_map, hGT]
  have hg : aeval θ P.g = (derivative G).eval θ := by
    rw [aev]; show eval θ ((derivative GT).map _) = _; rw [hd]
  have hHas : P.HasMap θ := ⟨by rw [aev]; show eval θ (GT.map _) = 0; rw [hGT]; exact hG0,
    isUnit_iff_ne_zero.2 (by rw [hg]; exact ne_zero_of_valuation hG1)⟩
  set Λ := P.lift θ hHas with hΛdef
  have hΛinj : Function.Injective Λ :=
    lift_injective P θ hHas (fun p hp => hker p (by rw [← aev]; exact hp))
  have hΛt : ∀ t, Λ (algebraMap (ChartSemistableRing S) P.Ring t) = f t := fun t => Λ.commutes t
  have hΛX : Λ P.X = θ := P.lift_X θ hHas
  set D := baseAlgebra S ⊔ Algebra.adjoin (valuationRing k w) {θ} with hD
  have hθD : θ ∈ D := (le_sup_right : Algebra.adjoin (valuationRing k w) {θ} ≤ D) (Algebra.subset_adjoin rfl)
  have hpD : ∀ p : Polynomial (ChartSemistableRing S), aeval θ p ∈ D := fun p => by
    rw [aev, eval_map]
    exact eval₂_mem _ _ _ (fun i => (le_sup_left : baseAlgebra S ≤ D) (range_le hf _)) hθD
  have hMemRIff : ∀ g, g ∈ S.R ↔ g ∈ localizationAtCenter w D := fun g => by rw [← SetLike.mem_coe, hR]; rfl
  have hΛR : ∀ z, Λ z ∈ S.R := by
    intro z
    obtain ⟨p, n, hp⟩ := exists_mul_mem_ring P z
    have h1 := congrArg Λ hp
    rw [map_mul, map_pow, ← aeval_algHom_apply, ← aeval_algHom_apply, hΛX] at h1
    have hd1 : w (aeval θ P.g ^ n) = 1 := by rw [map_pow, hg, hG1, one_pow]
    refine (hMemRIff _).2 ⟨aeval θ p, hpD p, aeval θ P.g ^ n, D.pow_mem (hpD _) n, hd1, ?_⟩
    rw [← h1, mul_div_cancel_right₀ _ (ne_zero_of_valuation hd1)]
  let EΩ : Subalgebra (valuationRing k w) Ω :=
    { carrier := Set.range Λ
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      algebraMap_mem' := fun c => ⟨algebraMap (ChartSemistableRing S) P.Ring (algebraMap (valuationRing k w) (ChartSemistableRing S) c), by
        rw [hΛt, f.commutes]⟩ }
  have hmemE : ∀ g, g ∈ EΩ ↔ ∃ z, Λ z = g := fun g => Iff.rfl
  have hDE : D ≤ EΩ := by
    refine sup_le (fun b hb => ?_) ?_
    · obtain ⟨t, rfl⟩ := le_range hf b hb
      exact ⟨_, hΛt t⟩
    · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨_, hΛX⟩
  set E := toField (K := K) EΩ
  let e : P.Ring →+* E :=
    { toFun := fun z => ⟨⟨Λ z, ring_le_fractionField S _ (hΛR z)⟩, ⟨z, rfl⟩⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; simp
      map_mul' := fun a b => by apply Subtype.ext; apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; apply Subtype.ext; simp
      map_add' := fun a b => by apply Subtype.ext; apply Subtype.ext; simp }
  have he : Function.Bijective e := by
    refine ⟨fun a b hab => hΛinj ?_, fun y => ?_⟩
    · have := congrArg (fun q : E => ((q : K) : Ω)) hab
      exact this
    · obtain ⟨z, hz⟩ := (hmemE _).1 y.2
      exact ⟨z, Subtype.ext (Subtype.ext hz)⟩
  let f' : ChartSemistableRing S →ₐ[valuationRing k w] E :=
    { toRingHom := e.comp (algebraMap (ChartSemistableRing S) P.Ring)
      commutes' := fun c => by
        apply Subtype.ext; apply Subtype.ext
        show Λ (algebraMap _ P.Ring (algebraMap (valuationRing k w) (ChartSemistableRing S) c)) = _
        rw [hΛt, f.commutes]
        rfl }
  have hf'v : ∀ t, (((f' t : E) : K) : Ω) = f t := fun t => hΛt t
  have het : f'.toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 inferInstance)
      (RingHom.Etale.of_bijective he)
  intro r c s hr hc hs
  subst hr hc hs
  refine ⟨toField (K := K) S.R, valueCoordsInField S, residueCoordsInField S, otherCoordsInField S, fun g => Iff.rfl,
    ⟨fun h => S.pi_ne (congrArg Subtype.val h), S.pi_lt, ⟨E, f', het, ?_, ?_, ?_, ?_, ?_⟩,
      isFractionRing_fractionField S, ?_, ?_, isResidueAlgIndependent_fractionField S, isValueIndependent_fractionField S⟩, fractionField_mono S, isPseudouniformizerMultiple_fractionField S⟩
  · intro i
    apply Subtype.ext
    rw [hf'v]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h0, fieldGenerator_zero]
    · rw [hx j, fieldGenerator_succ]
  · intro j; apply Subtype.ext; rw [hf'v, hy j]; rfl
  · intro l; apply Subtype.ext; rw [hf'v, hW l]; rfl
  · intro g hg
    obtain ⟨z, hz⟩ := (hmemE _).1 hg
    show w (g : Ω) ≤ 1
    rw [← hz]; exact valuation_le_one_of_mem_ring S _ (hΛR z)
  · intro g
    constructor
    · intro hgR
      obtain ⟨a, ha, b, hb, hb1, hab⟩ := (hMemRIff _).1 (show (g : Ω) ∈ S.R from hgR)
      have haR : a ∈ S.R := (hMemRIff a).2 (le_centerLocalRing D ha)
      have hbR : b ∈ S.R := (hMemRIff b).2 (le_centerLocalRing D hb)
      refine ⟨⟨a, ring_le_fractionField S a haR⟩, hDE ha, ⟨b, ring_le_fractionField S b hbR⟩, hDE hb, hb1, ?_⟩
      apply Subtype.ext
      show (g : Ω) = K.val (⟨a, ring_le_fractionField S a haR⟩ / ⟨b, ring_le_fractionField S b hbR⟩)
      rw [map_div₀]; exact hab
    · rintro ⟨a, ha, b, hb, hb1, rfl⟩
      obtain ⟨za, hza⟩ := (hmemE _).1 ha
      obtain ⟨zb, hzb⟩ := (hmemE _).1 hb
      have hb1' : w (b : Ω) = 1 := hb1
      show K.val (a / b) ∈ S.R
      rw [map_div₀, div_eq_mul_inv]
      refine S.R.mul_mem ?_ (inv_mem_ring S _ ?_ hb1')
      · show (a : Ω) ∈ S.R; rw [← hza]; exact hΛR za
      · show (b : Ω) ∈ S.R; rw [← hzb]; exact hΛR zb
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show w (valueCoordsInField S 0 : Ω) < 1; rw [fieldGenerator_zero]; exact S.x0_mem.2
    · show w (valueCoordsInField S j.succ : Ω) < 1; rw [fieldGenerator_succ]; exact (S.x_mem j).2
  · intro j; exact (S.y_mem j).2

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart
