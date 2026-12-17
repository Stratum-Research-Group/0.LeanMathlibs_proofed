import Foliation.AllRanks.Resolution.ChartRingGenerators

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ChartBaseChange

open Polynomial Resolution BlowupChartGenerators

variable {M M' : Type u} [CommRing M] [CommRing M'] {r : ℕ} (σ : M →+* M') (ci : BlowupChartData M r)

def chartInputMap : BlowupChartData M' r := ⟨ci.numContacts, ci.complementRank, ci.invariant, σ ∘ ci.contact, fun l i => σ (ci.transversalField l i),
  fun t i => σ (ci.β t i), ci.denominator, ci.exponent, ci.scaledWeight, ci.idealGens.map (fun g => (σ g.1, g.2)), σ ci.radicand⟩

theorem exists_list_map_eq_of_mem_image (S : Set (M × ℚ)) : ∀ l' : List (M' × ℚ),
    (∀ p ∈ l', p ∈ (Prod.map σ id) '' S) → ∃ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) ∧ l' = l.map (Prod.map σ id)
  | [], _ => ⟨[], by simp, rfl⟩
  | p' :: l', h => by
    obtain ⟨p, hp, rfl⟩ := h p' List.mem_cons_self
    obtain ⟨l, hl, rfl⟩ := exists_list_map_eq_of_mem_image S l' (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨p :: l, ?_, rfl⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hl q hq

theorem rees_image_eq_map (S : Set (M × ℚ)) (e : ℚ) : reesOfGens ((Prod.map σ id) '' S) e = (reesOfGens S e).map σ := by
  unfold reesOfGens
  rw [Ideal.map_span]
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨l', hl', he, rfl⟩
    obtain ⟨l, hl, rfl⟩ := exists_list_map_eq_of_mem_image σ S l' hl'
    refine ⟨(l.map Prod.fst).prod, ⟨l, hl, ?_, rfl⟩, ?_⟩
    · rw [List.map_map] at he
      exact he
    · rw [_root_.map_list_prod, List.map_map, List.map_map]
      rfl
  · rintro ⟨_, ⟨l, hl, he, rfl⟩, rfl⟩
    refine ⟨l.map (Prod.map σ id), fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, hl q hq, rfl⟩
    · rw [List.map_map]
      exact he
    · rw [_root_.map_list_prod, List.map_map, List.map_map]
      rfl

theorem reesGens_chartInputMap : (chartInputMap σ ci).reesGens = (Prod.map σ id) '' ci.reesGens := by
  ext q
  simp only [BlowupChartData.reesGens, chartInputMap, List.mem_map, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨g', n, ⟨⟨g, n0⟩, h0, he⟩, rfl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(g, (n0 : ℚ) / ci.denominator), ⟨g, n0, h0, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, n, h0, rfl⟩, rfl⟩
    exact ⟨σ g, n, ⟨(g, n), h0, rfl⟩, rfl⟩

theorem jr_chartInputMap (e : ℚ) : (chartInputMap σ ci).reesIdeal e = (ci.reesIdeal e).map σ := by
  unfold BlowupChartData.reesIdeal
  rw [reesGens_chartInputMap, rees_image_eq_map]

theorem poly_eval_mapped_radical_eq_zero : ci.radicalPolynomial.eval₂ ((algebraMap M' (chartInputMap σ ci).AdjoinRadicalAway).comp σ) (chartInputMap σ ci).radical = 0 := by
  rw [eval₂_poly, sub_eq_zero]
  exact radical_pow (chartInputMap σ ci)

def liftRootMap : ci.AdjoinRadical →+* (chartInputMap σ ci).AdjoinRadicalAway := AdjoinRoot.lift _ _ (poly_eval_mapped_radical_eq_zero σ ci)

theorem liftRootMap_root : liftRootMap σ ci (AdjoinRoot.root ci.radicalPolynomial) = (chartInputMap σ ci).radical := AdjoinRoot.lift_root _

theorem isUnit_liftRootMap_root : IsUnit (liftRootMap σ ci (AdjoinRoot.root ci.radicalPolynomial)) := by
  rw [liftRootMap_root]
  exact radical_isUnit _

def localizedChartMap : ci.AdjoinRadicalAway →+* (chartInputMap σ ci).AdjoinRadicalAway :=
  IsLocalization.Away.lift (S := ci.AdjoinRadicalAway) (AdjoinRoot.root ci.radicalPolynomial) (isUnit_liftRootMap_root σ ci)

theorem localizedChartMap_ι (f : M) : localizedChartMap σ ci (ci.toAdjoinRadicalAway f) = (chartInputMap σ ci).toAdjoinRadicalAway (σ f) := by
  unfold localizedChartMap
  rw [ι_eq_algebraMap, IsLocalization.Away.lift_eq]
  unfold liftRootMap
  rw [AdjoinRoot.lift_of]
  rfl

theorem localizedChartMap_radical : localizedChartMap σ ci ci.radical = (chartInputMap σ ci).radical := by
  unfold localizedChartMap BlowupChartData.radical
  rw [IsLocalization.Away.lift_eq]
  exact liftRootMap_root σ ci

theorem localizedChartMap_radicalInv : localizedChartMap σ ci ci.radicalInv = (chartInputMap σ ci).radicalInv := by
  have h1 : localizedChartMap σ ci ci.radicalInv * (chartInputMap σ ci).radical = 1 := by
    rw [← localizedChartMap_radical σ ci, ← _root_.map_mul, radicalInv_mul_radical, _root_.map_one]
  calc localizedChartMap σ ci ci.radicalInv = localizedChartMap σ ci ci.radicalInv * ((chartInputMap σ ci).radical * (chartInputMap σ ci).radicalInv) := by
        rw [radical_mul_radicalInv, mul_one]
    _ = (localizedChartMap σ ci ci.radicalInv * (chartInputMap σ ci).radical) * (chartInputMap σ ci).radicalInv := by rw [mul_assoc]
    _ = (chartInputMap σ ci).radicalInv := by rw [h1, one_mul]

theorem localizedChartMap_radical_mem_chartRing : localizedChartMap σ ci ci.radical ∈ (chartInputMap σ ci).chartRing := by
  rw [localizedChartMap_radical]
  exact BlowupChartData.radical_mem_chartRing _

theorem localizedChartMap_gen_mem_chartRing (q : M × ℕ) (hq : q ∈ ci.idealGens) :
    localizedChartMap σ ci (ci.toAdjoinRadicalAway q.1 * ci.radicalZpow (-(q.2 : ℤ))) ∈ (chartInputMap σ ci).chartRing := by
  rw [radicalZpow_neg_natCast, _root_.map_mul, _root_.map_pow, localizedChartMap_ι, localizedChartMap_radicalInv]
  exact ι_mul_radicalInv_pow_mem_of_generator (chartInputMap σ ci) (σ q.1) q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)

theorem localizedChartMap_mem_chartRing : ∀ m ∈ ci.chartRing, localizedChartMap σ ci m ∈ (chartInputMap σ ci).chartRing := by
  intro m hm
  unfold BlowupChartData.chartRing at hm
  induction hm using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨q, hq, rfl⟩
    · rw [Set.mem_singleton_iff.mp hy]
      exact localizedChartMap_radical_mem_chartRing σ ci
    · exact localizedChartMap_gen_mem_chartRing σ ci q hq
  | algebraMap a =>
    rw [show algebraMap M ci.AdjoinRadicalAway a = ci.toAdjoinRadicalAway a from rfl, localizedChartMap_ι]
    exact Subalgebra.algebraMap_mem _ (σ a)
  | add x y _ _ hx hy =>
    rw [_root_.map_add]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [_root_.map_mul]
    exact Subalgebra.mul_mem _ hx hy

def chartRingMap : ci.chartRing →+* (chartInputMap σ ci).chartRing :=
  ((localizedChartMap σ ci).comp ci.chartRing.val.toRingHom).codRestrict (chartInputMap σ ci).chartRing (fun m => localizedChartMap_mem_chartRing σ ci m m.2)

theorem coe_chartRingMap (m : ci.chartRing) : ((chartRingMap σ ci m : (chartInputMap σ ci).chartRing) : (chartInputMap σ ci).AdjoinRadicalAway) = localizedChartMap σ ci m := rfl

theorem chartBasis_chartInputMap_apply (j : Fin (ci.numContacts + ci.complementRank)) (i : Fin r) :
    (chartInputMap σ ci).chartBasis j i = localizedChartMap σ ci (ci.chartBasis j i) := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · refine (chartBasis_castAdd (chartInputMap σ ci) l i).trans ?_
    rw [chartBasis_castAdd ci l i, _root_.map_mul, _root_.map_pow, localizedChartMap_radical, localizedChartMap_ι]
    rfl
  · refine (chartBasis_natAdd (chartInputMap σ ci) t i).trans ?_
    rw [chartBasis_natAdd ci t i, localizedChartMap_ι]
    rfl

theorem chartBasis_chartInputMap (j : Fin (ci.numContacts + ci.complementRank)) :
    (chartInputMap σ ci).chartBasis j = fun i => localizedChartMap σ ci (ci.chartBasis j i) := _root_.funext (chartBasis_chartInputMap_apply σ ci j)

end Foliation.AllRanks.Resolution.ChartBaseChange
