import Mathlib
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.LaurentDescent.MultiLaurentLocalization
import Desingularization.FunctorialResolution.LaurentDescent.IntegralCoefficients
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.LaurentDescent

open AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

theorem mem_range_algebraMap_iff {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ} (y : MultiLaurent T n) :
    y ∈ (algebraMap (MultiLaurent R n) (MultiLaurent T n)).range ↔ ∀ m, y.coeff m ∈ Set.range (algebraMap R T) := by
  rw [RingHom.mem_range]
  have h := Set.ext_iff.mp (range_map (M := Fin n →₀ ℤ) (algebraMap R T).toAddMonoidHom) y
  simpa [Set.mem_range, AddMonoidAlgebra.algebraMap_def, coe_mapRingHom] using h

theorem algebraMap_multiLaurent_injective {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ}
    (h : Function.Injective (algebraMap R T)) : Function.Injective (algebraMap (MultiLaurent R n) (MultiLaurent T n)) :=
  map_injective (algebraMap R T).toAddMonoidHom h

theorem mem_normalizedChart_iff {S : Type u} [CommRing S] (J : Ideal S) (j : S) (x : Localization.Away j) :
    x ∈ normalizedBlowupChart J j ↔ IsIntegral (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) x := by
  rw [normalizedBlowupChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

variable {A : Type u} [CommRing A] (n : ℕ) (J : Ideal A) (j : A)

theorem blowupChart_multiLaurent_subset : ∀ x ∈ Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j),
    awayMultiLaurentEquiv n j x ∈ (algebraMap (MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n) (MultiLaurent (Localization.Away j) n)).range := by
  intro x hx
  unfold Desingularization.FunctorialResolution.FormalTubes.blowupChart at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [map_mul, awayMultiLaurentEquiv_algebraMap, awayMultiLaurentEquiv_invSelf, mem_range_algebraMap_iff]
    intro m
    have hm : s.coeff m ∈ J := (mem_map_algebraMap_iff_coeff J s).mp hs m
    simp only [coeff_mul_single_apply, coeff_algebraMap_multiLaurent, neg_zero, add_zero, sub_zero]
    exact ⟨⟨_, Algebra.subset_adjoin ⟨_, hm, rfl⟩⟩, rfl⟩
  | algebraMap s =>
    rw [awayMultiLaurentEquiv_algebraMap, mem_range_algebraMap_iff]
    intro m
    rw [coeff_algebraMap_multiLaurent]
    exact ⟨⟨_, Subalgebra.algebraMap_mem _ _⟩, rfl⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem single_zero_mem_blowupChart (b : Localization.Away j) (hb : b ∈ Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) :
    (awayMultiLaurentEquiv n j).symm (single 0 b) ∈
      Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j) := by
  unfold Desingularization.FunctorialResolution.FormalTubes.blowupChart at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    have h1 : single (0 : Fin n →₀ ℤ) (algebraMap A (Localization.Away j) a * IsLocalization.Away.invSelf j) =
        awayMultiLaurentEquiv n j (algebraMap (MultiLaurent A n) _ (algebraMap A (MultiLaurent A n) a) *
          IsLocalization.Away.invSelf (algebraMap A (MultiLaurent A n) j)) := by
      rw [map_mul, awayMultiLaurentEquiv_algebraMap, awayMultiLaurentEquiv_invSelf, algebraMap_multiLaurent_eq_single, algebraMap_multiLaurent_single, single_mul_single,
        add_zero]
    rw [h1, AlgEquiv.symm_apply_apply]
    exact Algebra.subset_adjoin ⟨_, Ideal.mem_map_of_mem _ ha, rfl⟩
  | algebraMap a =>
    rw [show single (0 : Fin n →₀ ℤ) (algebraMap A (Localization.Away j) a) =
        awayMultiLaurentEquiv n j (algebraMap (MultiLaurent A n) _ (algebraMap A (MultiLaurent A n) a)) by
      rw [awayMultiLaurentEquiv_algebraMap, algebraMap_multiLaurent_eq_single, algebraMap_multiLaurent_single], AlgEquiv.symm_apply_apply]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [single_add, map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [show single (0 : Fin n →₀ ℤ) (x * y) = single 0 x * single 0 y by rw [single_mul_single, add_zero],
      map_mul]
    exact mul_mem hx hy

theorem symm_algebraMap_mem_blowupChart (g : MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n) :
    (awayMultiLaurentEquiv n j).symm (algebraMap (MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n) (MultiLaurent (Localization.Away j) n) g) ∈
      Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j) := by
  rw [eq_sum_single g, map_finsuppSum, map_finsuppSum]
  unfold Finsupp.sum
  refine sum_mem fun m _ => ?_
  show (awayMultiLaurentEquiv n j).symm (algebraMap (MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n) (MultiLaurent (Localization.Away j) n)
    (single m (g.coeff m))) ∈
      Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j)
  rw [algebraMap_multiLaurent_single, show single m (algebraMap (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (Localization.Away j)
      (g.coeff m)) =
    single m 1 * single 0 (algebraMap (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) (Localization.Away j) (g.coeff m)) by
      rw [single_mul_single, add_zero, one_mul], map_mul]
  refine mul_mem ?_ (single_zero_mem_blowupChart n J j _ (g.coeff m).2)
  rw [show single m (1 : Localization.Away j) = awayMultiLaurentEquiv n j (algebraMap (MultiLaurent A n) _ (single m 1)) by
    rw [awayMultiLaurentEquiv_algebraMap, algebraMap_multiLaurent_single, map_one], AlgEquiv.symm_apply_apply]
  exact Subalgebra.algebraMap_mem _ _

theorem mem_normalizedChart_multiLaurent_iff (x : Localization.Away (algebraMap A (MultiLaurent A n) j)) :
    x ∈ normalizedBlowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j) ↔
      ∀ m, (awayMultiLaurentEquiv n j x).coeff m ∈ normalizedBlowupChart J j := by
  set ρ := algebraMap (MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n) (MultiLaurent (Localization.Away j) n) with hρ
  have ρinj : Function.Injective ρ := algebraMap_multiLaurent_injective Subtype.val_injective
  let e₀ : MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n ≃+* ρ.range :=
    RingEquiv.ofBijective ρ.rangeRestrict ⟨fun a b h => ρinj (congrArg Subtype.val h), ρ.rangeRestrict_surjective⟩
  let φ : Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j) →+*
      MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n := e₀.symm.toRingHom.comp
    (((awayMultiLaurentEquiv n j).toRingHom.comp
      (Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j)).val.toRingHom).codRestrict
        ρ.range (fun y => blowupChart_multiLaurent_subset n J j y.1 y.2))
  have hφ : ∀ y, ρ (φ y) = awayMultiLaurentEquiv n j y := fun y => by
    have := congrArg Subtype.val (e₀.apply_symm_apply ⟨awayMultiLaurentEquiv n j y, blowupChart_multiLaurent_subset n J j y.1 y.2⟩)
    exact this
  let φ' : MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n →+*
      Desingularization.FunctorialResolution.FormalTubes.blowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j) :=
    ((awayMultiLaurentEquiv n j).symm.toRingHom.comp ρ).codRestrict _ (fun g => symm_algebraMap_mem_blowupChart n J j g)
  rw [mem_normalizedChart_iff]
  constructor
  · intro hx m
    have h2 := IsIntegral.map_of_comp_eq φ (awayMultiLaurentEquiv n j).toRingHom (RingHom.ext fun y => hφ y) hx
    rw [mem_normalizedChart_iff]
    exact isIntegral_coeff h2 m
  · intro hx
    have h1 : IsIntegral (MultiLaurent (Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) n) (awayMultiLaurentEquiv n j x) :=
      isIntegral_of_coeff fun m => (mem_normalizedChart_iff J j _).mp (hx m)
    have h2 := IsIntegral.map_of_comp_eq φ' (awayMultiLaurentEquiv n j).symm.toRingHom (RingHom.ext fun g => rfl) h1
    convert h2 using 1
    exact ((awayMultiLaurentEquiv n j).symm_apply_apply x).symm

noncomputable def laurentChartHom : MultiLaurent (normalizedBlowupChart J j) n →+*
    normalizedBlowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j) :=
  ((awayMultiLaurentEquiv n j).symm.toRingHom.comp (algebraMap (MultiLaurent (normalizedBlowupChart J j) n) (MultiLaurent (Localization.Away j) n))).codRestrict
    (normalizedBlowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j)) fun g => by
    rw [mem_normalizedChart_multiLaurent_iff]
    intro m
    show ((awayMultiLaurentEquiv n j) ((awayMultiLaurentEquiv n j).symm (algebraMap (MultiLaurent (normalizedBlowupChart J j) n) (MultiLaurent (Localization.Away j) n) g))).coeff m ∈
      normalizedBlowupChart J j
    rw [AlgEquiv.apply_symm_apply, coeff_algebraMap_multiLaurent]
    exact (g.coeff m).2

theorem laurentChartHom_bijective : Function.Bijective (laurentChartHom n J j) := by
  constructor
  · intro a b h
    have h1 : (awayMultiLaurentEquiv n j).symm (algebraMap (MultiLaurent (normalizedBlowupChart J j) n) (MultiLaurent (Localization.Away j) n) a) =
        (awayMultiLaurentEquiv n j).symm (algebraMap (MultiLaurent (normalizedBlowupChart J j) n) (MultiLaurent (Localization.Away j) n) b) :=
      congrArg Subtype.val h
    exact algebraMap_multiLaurent_injective Subtype.val_injective ((awayMultiLaurentEquiv n j).symm.injective h1)
  · intro y
    have hy : awayMultiLaurentEquiv n j y ∈ (algebraMap (MultiLaurent (normalizedBlowupChart J j) n) (MultiLaurent (Localization.Away j) n)).range := by
      rw [mem_range_algebraMap_iff]
      intro m
      exact ⟨⟨_, (mem_normalizedChart_multiLaurent_iff n J j y).mp y.2 m⟩, rfl⟩
    obtain ⟨g, hg⟩ := hy
    refine ⟨g, Subtype.ext ?_⟩
    show (awayMultiLaurentEquiv n j).symm (algebraMap (MultiLaurent (normalizedBlowupChart J j) n) (MultiLaurent (Localization.Away j) n) g) = ↑y
    rw [hg, AlgEquiv.symm_apply_apply]

noncomputable def laurentChartEquiv : MultiLaurent (normalizedBlowupChart J j) n ≃+*
    normalizedBlowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j) :=
  RingEquiv.ofBijective (laurentChartHom n J j) (laurentChartHom_bijective n J j)

theorem laurentChartEquiv_algebraMap (t : A) :
    laurentChartEquiv n J j (algebraMap (normalizedBlowupChart J j) (MultiLaurent (normalizedBlowupChart J j) n) (algebraMap A (normalizedBlowupChart J j) t)) =
      algebraMap (MultiLaurent A n) (normalizedBlowupChart (J.map (algebraMap A (MultiLaurent A n))) (algebraMap A (MultiLaurent A n) j))
        (algebraMap A (MultiLaurent A n) t) := by
  apply Subtype.ext
  show (awayMultiLaurentEquiv n j).symm (algebraMap (MultiLaurent (normalizedBlowupChart J j) n) (MultiLaurent (Localization.Away j) n)
      (algebraMap (normalizedBlowupChart J j) (MultiLaurent (normalizedBlowupChart J j) n) (algebraMap A (normalizedBlowupChart J j) t))) =
    algebraMap (MultiLaurent A n) (Localization.Away (algebraMap A (MultiLaurent A n) j)) (algebraMap A (MultiLaurent A n) t)
  apply (awayMultiLaurentEquiv n j).injective
  rw [AlgEquiv.apply_symm_apply, awayMultiLaurentEquiv_algebraMap, algebraMap_multiLaurent_eq_single, algebraMap_multiLaurent_single,
    algebraMap_multiLaurent_eq_single, algebraMap_multiLaurent_single]
  rfl

end Desingularization.FunctorialResolution.LaurentDescent
