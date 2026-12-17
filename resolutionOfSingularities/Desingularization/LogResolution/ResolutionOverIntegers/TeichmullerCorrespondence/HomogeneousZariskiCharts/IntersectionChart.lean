import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorusTorsorAffineCover
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] {jj r N m : ℕ} {G : TorusGrading Λ K₁ jj}
  {A₁ : Subalgebra Λ K₁} {π : IdealSheaf Λ K₁} {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ} {B : Fin N → Subalgebra Λ K₁}
  {x : Fin N → Fin r → K₁} {lam : Fin r → K₂} {f : Fin m → K₁} {c : Fin m → Fin N}

theorem exists_sum_mul_pow_eq_one (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) (M : ℕ) :
    ∃ d : Fin m → K₁, (∀ j, d j ∈ A₁) ∧ ∑ j, d j * f j ^ M = 1 := by
  have h1 : (1 : K₁) ∈ spanIn A₁ (Set.range fun j => f j ^ M) := hb.span_local.2 fun R hR => by
    obtain ⟨j, hj⟩ := h.fcov R hR
    have hu := isUnitIn_pow hj M
    have e : (1 : K₁) = (f j ^ M)⁻¹ * f j ^ M := (inv_mul_cancel₀ hu.2.1).symm
    rw [e]
    have := Submodule.smul_mem (Submodule.span R (Set.range fun j => f j ^ M)) (⟨_, hu.2.2⟩ : R)
      (Submodule.subset_span ⟨j, rfl⟩)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    exact this
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
  refine ⟨fun j => (d j : K₁), fun j => (d j).2, ?_⟩
  rw [← hd]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Subalgebra.smul_def, smul_eq_mul]

theorem exists_sum_mul_pow_eq_one_intersectionChart (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) (M : ℕ) :
    ∃ d : Fin m → K₂, (∀ j, d j ∈ intersectionChart A₁ x lam f c) ∧ ∑ j, d j * algebraMap K₁ K₂ (f j) ^ M = 1 := by
  obtain ⟨d, hd, e⟩ := exists_sum_mul_pow_eq_one hb h M
  refine ⟨fun j => algebraMap K₁ K₂ (d j), fun j => algebraMap_mem_intersectionChart_of_mem (hd j), ?_⟩
  have := congrArg (algebraMap K₁ K₂) e
  simpa only [map_sum, map_mul, map_pow, map_one] using this

theorem fg_intersectionChart [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hL : LaurentChartProperties Λ) (h : AffineCoverData G A₁ π E α B x lam f c) :
    (intersectionChart A₁ x lam f c).FG := by
  have hfg : ∀ j, (laurentChartAway A₁ x lam f c j).FG := fun j => (isNormalAffineChart_laurentChartAway hb hL h j).1.1
  choose T hT using hfg
  have hn2 : ∀ j, ∃ n, ∀ t ∈ T j, algebraMap K₁ K₂ (f j) ^ n * t ∈ intersectionChart A₁ x lam f c := by
    intro j
    have key : ∀ t ∈ T j, ∃ n, ∀ n', n ≤ n' → algebraMap K₁ K₂ (f j) ^ n' * t ∈ intersectionChart A₁ x lam f c := by
      intro t ht
      obtain ⟨n, hn⟩ := (hb.mem_away (algebraMap_cover_mem_intersectionChart h j) (algebraMap_cover_ne_zero h j)).1
        (by rw [← laurentChartAway_eq_away_intersectionChart hb h j, ← hT j]; exact Algebra.subset_adjoin ht)
      exact ⟨n, fun n' hn' => by
        rw [← Nat.sub_add_cancel hn', pow_add, mul_assoc]; exact mul_mem (pow_mem (algebraMap_cover_mem_intersectionChart h j) _) hn⟩
    choose! n hn using key
    exact ⟨(T j).sup n, fun t ht => hn t ht _ (Finset.le_sup ht)⟩
  choose n hn using hn2
  let S : Set K₂ := ⋃ j, (fun t => algebraMap K₁ K₂ (f j) ^ n j * t) '' (T j : Set K₂)
  have hSfin : S.Finite := Set.finite_iUnion fun j => (T j).finite_toSet.image _
  let D : Subalgebra Λ K₂ := mapToExtensionField (K' := K₂) A₁ ⊔ Algebra.adjoin Λ S
  have hDfg : D.FG := Subalgebra.FG.sup (Subalgebra.FG.map _ h.chart.1)
    ⟨hSfin.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hupD : ∀ b ∈ A₁, algebraMap K₁ K₂ b ∈ D := fun b hb' =>
    (le_sup_left : mapToExtensionField (K' := K₂) A₁ ≤ D) ⟨b, hb', rfl⟩
  suffices e : intersectionChart A₁ x lam f c = D by rw [e]; exact hDfg
  apply le_antisymm
  · intro y hy
    have hk : ∀ j, ∃ k, algebraMap K₁ K₂ (f j) ^ k * y ∈ D := by
      intro j
      refine (hb.mem_away (hupD _ (h.fmem j)) (algebraMap_cover_ne_zero h j)).1 ?_
      have hyj : y ∈ laurentChartAway A₁ x lam f c j := mem_intersectionChart_iff.1 hy j
      rw [← hT j] at hyj
      refine (Algebra.adjoin_le ?_ : Algebra.adjoin Λ (T j : Set K₂) ≤ away D _) hyj
      intro t ht
      have ht' : algebraMap K₁ K₂ (f j) ^ n j * t ∈ D :=
        (le_sup_right : Algebra.adjoin Λ S ≤ D) (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨j, t, ht, rfl⟩))
      have e : t = algebraMap K₁ K₂ (f j) ^ n j * t * (algebraMap K₁ K₂ (f j))⁻¹ ^ n j := by
        rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (algebraMap_cover_ne_zero h j), one_pow, one_mul]
      rw [e]; exact mul_mem (le_away _ _ ht') (pow_mem (inv_mem_away _ _) _)
    choose k hk using hk
    obtain ⟨d₁, hd₁, hsum₁⟩ := exists_sum_mul_pow_eq_one hb h (Finset.univ.sup k)
    have hsum : ∑ j, algebraMap K₁ K₂ (d₁ j) * algebraMap K₁ K₂ (f j) ^ (Finset.univ.sup k) = 1 := by
      simpa only [map_sum, map_mul, map_pow, map_one] using congrArg (algebraMap K₁ K₂) hsum₁
    have hM : ∀ j, algebraMap K₁ K₂ (f j) ^ (Finset.univ.sup k) * y ∈ D := fun j => by
      have hle : k j ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ j)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
      exact mul_mem (pow_mem (hupD _ (h.fmem j)) _) (hk j)
    have e : y = ∑ j, algebraMap K₁ K₂ (d₁ j) * (algebraMap K₁ K₂ (f j) ^ (Finset.univ.sup k) * y) := by
      simp only [← mul_assoc, ← Finset.sum_mul, hsum, one_mul]
    rw [e]
    exact sum_mem fun j _ => mul_mem (hupD _ (hd₁ j)) (hM j)
  · refine sup_le ?_ ?_
    · rintro _ ⟨b, hb', rfl⟩; exact algebraMap_mem_intersectionChart_of_mem hb'
    · rw [Algebra.adjoin_le_iff]
      intro z hz
      obtain ⟨j, t, ht, rfl⟩ := Set.mem_iUnion.1 hz
      exact hn j t ht

theorem exists_mem_intersectionChart_eq_div [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hL : LaurentChartProperties Λ) (h : AffineCoverData G A₁ π E α B x lam f c) :
    ∀ z : K₂, ∃ a ∈ intersectionChart A₁ x lam f c, ∃ b ∈ intersectionChart A₁ x lam f c, b ≠ 0 ∧ z = a / b := by
  intro z
  obtain ⟨j, -⟩ := h.fcov ⊤ (hb.top h.chart.2.1)
  obtain ⟨a, ha, b, hb', hb0, rfl⟩ := (isNormalAffineChart_laurentChartAway hb hL h j).1.2.1 z
  rw [laurentChartAway_eq_away_intersectionChart hb h j] at ha hb'
  obtain ⟨n, hn⟩ := (hb.mem_away (algebraMap_cover_mem_intersectionChart h j) (algebraMap_cover_ne_zero h j)).1 ha
  obtain ⟨k, hk⟩ := (hb.mem_away (algebraMap_cover_mem_intersectionChart h j) (algebraMap_cover_ne_zero h j)).1 hb'
  have hg := algebraMap_cover_ne_zero h j
  refine ⟨_ ^ k * (_ ^ n * a), mul_mem (pow_mem (algebraMap_cover_mem_intersectionChart h j) _) hn, _ ^ n * (_ ^ k * b),
    mul_mem (pow_mem (algebraMap_cover_mem_intersectionChart h j) _) hk,
    mul_ne_zero (pow_ne_zero _ hg) (mul_ne_zero (pow_ne_zero _ hg) hb0), ?_⟩
  rw [mul_left_comm _ _ a, mul_left_comm _ _ b, ← mul_assoc, ← mul_assoc, mul_comm (_ ^ k),
    mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hg))]

theorem mem_intersectionChart_of_isIntegral [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hL : LaurentChartProperties Λ) (h : AffineCoverData G A₁ π E α B x lam f c) :
    ∀ z : K₂, IsIntegral (intersectionChart A₁ x lam f c) z → z ∈ intersectionChart A₁ x lam f c := by
  intro z hz
  refine mem_intersectionChart_iff.2 fun j => (isNormalAffineChart_laurentChartAway hb hL h j).1.2.2 z ?_
  have hle : intersectionChart A₁ x lam f c ≤ laurentChartAway A₁ x lam f c j := iInf_le _ j
  letI : Algebra (intersectionChart A₁ x lam f c) (laurentChartAway A₁ x lam f c j) := (Subalgebra.inclusion hle).toAlgebra
  haveI : IsScalarTower (intersectionChart A₁ x lam f c) (laurentChartAway A₁ x lam f c j) K₂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hz.tower_top

theorem isNormalAffineChart_intersectionChart [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hL : LaurentChartProperties Λ) (h : AffineCoverData G A₁ π E α B x lam f c) :
    IsNormalAffineChart (intersectionChart A₁ x lam f c) :=
  ⟨fg_intersectionChart hb hL h, exists_mem_intersectionChart_eq_div hb hL h, mem_intersectionChart_of_isIntegral hb hL h⟩

theorem exists_isUnitIn_of_mem_spec_intersectionChart (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) {R : Subalgebra Λ K₂}
    (hR : R ∈ spec (intersectionChart A₁ x lam f c)) : ∃ j, IsUnitIn R (algebraMap K₁ K₂ (f j)) := by
  obtain ⟨hloc, hle, -⟩ := hb.spec_iff.1 hR
  by_contra hno
  push Not at hno
  obtain ⟨d, hd, hsum⟩ := exists_sum_mul_pow_eq_one_intersectionChart hb h 1
  have hmem : (1 : K₂) ∈ spanIn R (nonUnitsIn R) := by
    rw [← hsum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hnu : algebraMap K₁ K₂ (f j) ^ 1 ∈ nonUnitsIn R :=
      ⟨hle (pow_mem (algebraMap_cover_mem_intersectionChart h j) 1), by rw [pow_one]; exact hno j⟩
    have := Submodule.smul_mem (Submodule.span R (nonUnitsIn R)) (⟨d j, hle (hd j)⟩ : R) (Submodule.subset_span hnu)
    rw [Subalgebra.smul_def, smul_eq_mul] at this; exact this
  rw [hb.nonU_add hloc] at hmem
  exact hmem.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem mem_spec_intersectionChart_iff [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hL : LaurentChartProperties Λ) (h : AffineCoverData G A₁ π E α B x lam f c)
    {R : Subalgebra Λ K₂} : R ∈ spec (intersectionChart A₁ x lam f c) ↔ ∃ j, R ∈ spec (laurentChartAway A₁ x lam f c j) := by
  have hch := isNormalAffineChart_intersectionChart hb hL h
  constructor
  · intro hR
    obtain ⟨j, hj⟩ := exists_isUnitIn_of_mem_spec_intersectionChart hb h hR
    refine ⟨j, ?_⟩
    rw [laurentChartAway_eq_away_intersectionChart hb h j, (hb.away_chart hch (algebraMap_cover_mem_intersectionChart h j) (algebraMap_cover_ne_zero h j)).2]
    exact ⟨hR, hj⟩
  · rintro ⟨j, hR⟩
    rw [laurentChartAway_eq_away_intersectionChart hb h j, (hb.away_chart hch (algebraMap_cover_mem_intersectionChart h j) (algebraMap_cover_ne_zero h j)).2] at hR
    exact hR.1
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
