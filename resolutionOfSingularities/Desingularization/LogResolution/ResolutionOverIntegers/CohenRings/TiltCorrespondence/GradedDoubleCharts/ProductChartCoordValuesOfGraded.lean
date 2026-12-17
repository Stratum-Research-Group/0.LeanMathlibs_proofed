import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.HomogeneousChartCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CoordinateMonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedZariskiChartOverMixedLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductZariskiChartCoordValues
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.existsProductZariskiChartWithCoordValues_of_graded {p : ℕ} [Fact p.Prime] (Λ : Type u) [CommRing Λ] (hG : GradedZariskiChartOverMixedLaurentExtension (p := p) Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsProductZariskiChartWithCoordValues (p := p) Λ := by
  intro K₁ K₂ _ _ _ _ _ _ _ _ jj r F₁ F₂ zc₁ a la I J μ X α hr hzc haz hla ha0 hp hg1 hg2 hα1 hJ hun hαm hind hsp hpi
  have hl0 : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X i ≠ 0 := fun i => hind.ne_zero i
  have hx0 : ∀ i (hi : i ∈ I), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ ⟨i, hi⟩).1 ≠ 0 :=
    fun i hi h => hl0 i (by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, hi, h])
  have hB := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.productChartRing_eq_awayMixedLaurentExtension zc₁ μ X a
  have hzw : ∀ i, ∃ g, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X i ∈ F₂.G.pc g := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨g, hg⟩ : ∃ g, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ (μ ⟨i, hi⟩).1 ∈ F₁.G.pc g :=
        hzc.2.elim fun 𝒢 h => ⟨_, h.1 _ (hJ (μ ⟨i, hi⟩).2)⟩
      refine ⟨torusWeight jj r i + -extendWeight jj r g, ?_⟩
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, dif_pos hi, div_eq_mul_inv]
      exact F₂.G.mul _ _ _ _ (hg2 i) (F₂.G.inv _ _ (hg1 _ _ hg))
    · exact ⟨torusWeight jj r i, by simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, dif_neg hi]; exact hg2 i⟩
  have hcompat : ∀ (m : Fin (jj + r) → ℤ) (x : K₁), x ∈ (boundaryVarietyExtendByZero (r := r) F₁).G.pc m →
      algebraMap K₁ K₂ x ∈ F₂.G.pc m := by
    intro m x hx
    rcases mem_extendedPiece (G := F₁.G) (r := r) hx with ⟨l, rfl, hx'⟩ | rfl
    · exact hg1 l x hx'
    · rw [map_zero]; exact zero_mem _
  have hsp' : spec (awayMixedLaurentExtension zc₁.A a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X : Fin (r + 0) → K₂)) ⊆ F₂.X := by
    rw [← hB]; exact hsp
  have hpiU : ∀ R' ∈ spec (awayMixedLaurentExtension zc₁.A a (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X : Fin (r + 0) → K₂)),
      pullback F₂.X F₂.π R' = pullToExtension (boundaryVarietyExtendByZero (r := r) F₁).X (pullback (boundaryVarietyExtendByZero (r := r) F₁).X (boundaryVarietyExtendByZero (r := r) F₁).π) R' := by
    intro R' hR'
    rw [← hB] at hR'
    rw [hpi R' hR']
    have hAX : spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) ⊆ F₁.X := fun R hR => zc₁.sub (ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away haz ha0 hR).1
    have hJ' : ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a), pullback F₁.X F₁.π R =
        spanIn R {((∏ i, zc₁.xA i ^ zc₁.C.α i : zc₁.A) : K₁)} :=
      fun R hR => zc₁.pi R (ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away haz ha0 hR).1
    have hAB : ∀ b ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a, algebraMap K₁ K₂ b ∈ productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X) X :=
      fun b hb => Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)))
    have h := ExistsZariskiChartOnPolynomialExtension.pullToExtension_eq_spanIn F₁.var hAX hJ' hAB hR'
    show _ = pullToExtension F₁.X (pullback F₁.X F₁.π) R'
    rw [h]
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.spanIn_algebraMap_prod_coordinate_pow_eq zc₁ μ X α a hun hαm hx0 hl0 (le_of_mem_spec hR')).symm
  obtain ⟨zc', hA', hinv', 𝒢', σ', Φ', g1, g2, g3, hco', hΦt, hΦι, hxs', hα', -⟩ := hG K₁ K₂ (jj + r) (boundaryVarietyExtendByZero (r := r) F₁) F₂
    zc₁ a (extendWeight jj r la) r 0 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X : Fin (r + 0) → K₂) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.isHomogeneousZariskiChart_boundaryVarietyExtendByZero r F₁ zc₁ hzc) haz
    (by show a ∈ extendedPiece r F₁.G _; rw [extendedPiece_extendWeight]; exact hla) ha0 hind hzw hp hcompat hsp' hpiU
  have hT : ∀ l, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' (σ'.symm (Sum.inl l)) = algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l) := fun l => by
    rw [hco', Equiv.apply_symm_apply]; rfl
  have hZ : ∀ i : Fin r, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' (σ'.symm (Sum.inr i)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X i := fun i => by
    rw [hco', Equiv.apply_symm_apply]; rfl
  have hvals : ∀ v : Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I},
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' (σ'.symm (Sum.inl l))) (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' (σ'.symm (Sum.inr i))) v =
      Sum.elim X (Sum.elim (fun l' => algebraMap K₁ K₂ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l'.1)) (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X i.1)) v := by
    intro v
    simp only [hT, hZ]
    rcases v with i | l | i
    · by_cases hi : i ∈ I
      · simp only [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, dif_pos hi, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, Sum.elim_inl]
        exact mul_div_cancel₀ _ ((map_ne_zero _).2 (hx0 i hi))
      · simp [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue, hi, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate]
    · simp [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue]
    · simp [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue]
  have hαn : ∀ l i, σ' l = Sum.inr i → zc'.C.α l = 0 := fun l i h => by
    refine zc'.C.α_zero l fun hl => ?_
    obtain ⟨l', h', -⟩ := (hxs' l).1 hl
    rw [h] at h'; exact Sum.inr_ne_inl h'
  have hpi' : ∀ R ∈ spec zc'.A, pullback F₂.X F₂.π R = spanIn R {(∏ i, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts.chartCoordValue μ (fun l => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' (σ'.symm (Sum.inl l)))
      (fun i => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' (σ'.symm (Sum.inr i))) (Sum.inl i) ^ α i)} := by
    intro R hR
    rw [hA', ← hB] at hR
    rw [hpi R hR]
    simp only [hvals, Sum.elim_inl]
  have unitK : ∀ y : zc'.A, (y : K₂) ≠ 0 → (y : K₂)⁻¹ ∈ zc'.A → IsUnit y := fun y h0 hi =>
    IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  have hAt : zc'.A = productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ X) X := by rw [hA', ← hB]
  obtain ⟨zc₂, hzh₂, hA₂, σ, hco₂, hxs₂, hα₂, e, het, heι⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.exists_homogeneousZariskiChart_chartCoordValue (n₁ := zc₁.n) (r := r) F₂ zc' σ' μ α
    zc₁.C.α ⟨hinv', 𝒢', g1, fun i => by have := g3 i; rw [← hZ i] at this; exact this, g2⟩ hα'
    (fun l i h => hαn l i h) hαm hα1 hr
    (fun i => unitK _ (by have := hl0 i; rwa [← hZ i] at this) (by
      change (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' _)⁻¹ ∈ _
      rw [hZ i, hAt]
      by_cases hi : i ∈ I
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, hi, Or.inr rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨i, hi, Or.inr (by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, hi])⟩)))
    (fun l hl h0 => by
      obtain ⟨n0, hi⟩ := hun l (by by_contra hx; exact h0 (zc₁.C.α_zero l hx)) hl
      refine unitK _ ?_ ?_
      · change Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' _ ≠ 0
        rw [hT l]; exact (map_ne_zero _).2 n0
      · change (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc' _)⁻¹ ∈ _
        rw [hT l, hAt, ← map_inv₀]
        exact Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨_, hi, rfl⟩)))) hpi'
  refine ⟨zc₂, hzh₂, by rw [hA₂, hAt], σ, e.toRingHom.comp Φ', fun k => by rw [hco₂, hvals], fun l l' h => ?_,
    fun b y s₀ hy hs => ?_, hxs₂, hα₂⟩
  · rw [het l, h]
    exact congrArg e (hΦt _ _ (σ'.apply_symm_apply _))
  · have hy' : (y : K₂) ∈ zc'.A := hA₂ ▸ y.2
    exact heι ⟨y, hy'⟩ y _ rfl (hΦι b ⟨y, hy'⟩ s₀ hy hs)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
