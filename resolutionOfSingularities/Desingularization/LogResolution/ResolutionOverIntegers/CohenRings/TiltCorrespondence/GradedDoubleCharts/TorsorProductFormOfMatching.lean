import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusFiberCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductZariskiChartCoordValues
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.torsorProductFormOverChart_of_boundaryCoordinatesMatchLocally {p : ℕ} [Fact p.Prime] (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryCoordinatesMatchLocally (p := p) Λ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsProductZariskiChartWithCoordValues (p := p) Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductFormOverChart Λ hB := by
  intro K₁ _ _ _ K₂ _ _ _ _ _ jj r N F₁ A₁ E α B x lam AA₀ F₂ _ _ hcons R₂ hR₂ hbd zc₁ R₁ hzc hR₁ hdom
  obtain ⟨hA₁, hX₁, hsnc, hDD, hind, -, hAA, hspec, hpre, hX₂, hp, hπ, hg1, hg2⟩ := hcons
  obtain ⟨a, la, I, J, μ, haA, hla, ha0, hR₁a, hsub, hJ, hun, hαm, hloc⟩ :=
    hM K₁ jj r N F₁ A₁ E α B x hA₁ hX₁ hsnc hDD zc₁ R₁ hzc hR₁
  have hzs : spec zc₁.A ⊆ spec A₁ := fun R hR => by have h := zc₁.sub hR; rwa [hX₁] at h
  have hA₁z : A₁ ≤ zc₁.A := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset hzs
  have hzB : zc₁.A ≤ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset hsub
  have hloceq : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset hzB (Set.singleton_subset_iff.2 (inv_mem_adjoinInverse A₁ a)))
    · exact Algebra.adjoin_le (Set.union_subset (fun y hy => le_adjoinInverse _ a (hA₁z hy))
        (Set.singleton_subset_iff.2 (inv_mem_adjoinInverse _ a)))
  have hx0 : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ i ≠ 0 := fun i => (hloc.2.2.2.1 i).2.1
  have hx1 : ∀ i ∉ I, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ i = 1 := fun i hi => by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation, hi]
  have hlam : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ lam = torusFiberCoords (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ) lam := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.fiberCoordinate_eq_torusFiberCoords_localEquation zc₁ μ lam
  have hring : productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ lam) lam =
      laurentChart (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) (torusFiberCoords (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ) lam) := by
    rw [hloceq, hlam]; exact productChartRing_eq_laurentChart _ _ _ _ hx1
  have hL := hpre (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation zc₁ μ) hloc
  have hspec2 : spec (productChartRing (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a) I (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ lam) lam) =
      {R | R ∈ F₂.X ∧ ∀ b ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a, algebraMap K₁ K₂ b ∈ R} := by
    rw [hring, hL, hX₂]
  have hindep : AlgebraicIndependent K₁ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ lam) := by
    rw [hlam]; exact ExistsTorsorWithMonomialBoundaryNoetherian.algebraicIndependent_div_algebraMap hind _ hx0
  have hπ2 : ∀ R ∈ F₂.X, pullback F₂.X F₂.π R = spanIn R {∏ i, lam i ^ α i} := fun R hR => pullback_of_eq_spanIn_singleton hπ hR
  have hun' : ∀ l ∈ zc₁.C.xs, l ∉ J → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l ≠ 0 ∧ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.coordinateValue zc₁ l)⁻¹ ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse zc₁.A a := by
    rw [hloceq]; exact hun
  have hr : 0 < r := Nat.pos_of_ne_zero fun h0 => hbd (by
    subst h0; rw [hπ2 R₂ hR₂]; exact Submodule.subset_span (by simp))
  obtain ⟨zc₂, hzh, hA₂, σ, Φ, hco, hΦ, hΦι, hxs, hαs⟩ := hC K₁ K₂ jj r F₁ F₂ zc₁ a la I J μ lam α hr hzc (hA₁z haA) hla ha0 hp hg1
    hg2 hDD.2.2.1 hJ hun' hαm hindep (by rw [hspec2]; exact fun R hR => hR.1)
    (fun R hR => hπ2 R (by rw [hspec2] at hR; exact hR.1))
  have hA₁AA : ∀ f ∈ A₁, algebraMap K₁ K₂ f ∈ AA₀ := by
    intro f hf
    apply ExistsZariskiChartOnPolynomialExtension.mem_of_forall_mem_spec
    intro R hR
    rw [hspec] at hR
    obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hR
    apply le_of_mem_spec hc
    apply Algebra.subset_adjoin
    left; left
    have hle : A₁ ≤ B c := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset (hDD.2.2.2.1 c).2.2.1
    exact Subalgebra.mem_map.2 ⟨f, hle hf, rfl⟩
  have ha'AA : algebraMap K₁ K₂ a ∈ AA₀ := hA₁AA a haA
  have ha'0 : algebraMap K₁ K₂ a ≠ 0 := (map_ne_zero _).2 ha0
  have hB₁R : ∀ R : Subalgebra Λ K₂, (∀ f ∈ A₁, algebraMap K₁ K₂ f ∈ R) → IsUnitIn R (algebraMap K₁ K₂ a) →
      ∀ b ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a, algebraMap K₁ K₂ b ∈ R := by
    intro R hA hu b hb
    have : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse A₁ a ≤ comapBase R := Algebra.adjoin_le (Set.union_subset (fun f hf => hA f hf)
      (Set.singleton_subset_iff.2 (by
        show algebraMap K₁ K₂ a⁻¹ ∈ R
        rw [map_inv₀]; exact hu.2.2)))
    exact this hb
  have hAeq : zc₂.A = Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse AA₀ (algebraMap K₁ K₂ a) := by
    rw [hA₂]
    apply le_antisymm
    · apply Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset
      intro R hR
      obtain ⟨hRA, hu⟩ := ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away ha'AA ha'0 hR
      rw [hspec2]
      refine ⟨hX₂ ▸ hRA, hB₁R R (fun f hf => le_of_mem_spec hRA (hA₁AA f hf)) hu⟩
    · apply Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset
      intro R hR
      rw [hspec2] at hR
      obtain ⟨hRX, hRb⟩ := hR
      rw [hX₂] at hRX
      refine ToricExtension.AwayLocalization.mem_spec_away_of_isUnitIn ha'AA ha'0 hRX ⟨hRb a (le_adjoinInverse _ _ haA), ha'0, ?_⟩
      rw [← map_inv₀]; exact hRb _ (inv_mem_adjoinInverse _ _)
  have hR₂c : R₂ ∈ spec zc₂.A := by
    rw [hA₂, hspec2]
    exact ⟨hR₂, fun b hb => hdom.1 (le_of_mem_spec hR₁a hb)⟩
  refine ⟨a, la, zc₂, haA, hla, ha0, hR₁a, hR₂c, hzh, hAeq, hzB, hsub, I, J, μ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ lam, hJ, hun,
    fun i hi => ⟨?_, hαm i hi, ?_⟩, ?_, ?_, ?_, σ, Φ, fun l i h => by rw [hco, h]; rfl, hΦ,
    fun l i h => ⟨zc₂.xA l, (hco l).trans (by rw [h]; rfl), zc₂.hx l⟩, hΦι, hxs, hαs⟩
  · have h0 := hx0 i
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation, dif_pos hi] at h0
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, dif_pos hi]
    exact div_mul_cancel₀ _ ((map_ne_zero _).2 h0)
  · obtain ⟨l, hl⟩ := (hloc.2.2.2.1 i).2.2
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.localEquation, dif_pos hi] at hl
    refine ⟨l, hl, ?_⟩
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate, dif_pos hi]
    rw [div_eq_mul_inv, sub_eq_add_neg]
    exact F₂.G.mul _ _ _ _ (hg2 i) (F₂.G.inv _ _ (hg1 l _ hl))
  · have e : (fun i : Fin r => if i ∈ I then Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ lam i else lam i) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate zc₁ μ lam := by
      funext i
      by_cases hi : i ∈ I
      · simp [hi]
      · simp [hi, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.fiberCoordinate]
    rw [e]; exact hindep
  · rw [hA₂, hloceq]; rfl
  · rw [hA₂]; exact hspec2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
