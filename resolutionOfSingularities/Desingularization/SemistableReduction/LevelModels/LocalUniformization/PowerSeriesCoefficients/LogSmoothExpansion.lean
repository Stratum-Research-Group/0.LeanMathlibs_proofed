import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialPullbackSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialTermNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslationScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToEquivariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma logSmooth_expansionOfList_of_isUnitIn_radius (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hM : ModelProperties vk) (hCh : ChainProperties vk) (hSA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk)
    (hSubm : LogSubmersiveOfUnitLogJacobian vk)
    (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk) {j} {F : EquivariantVarietyWithBoundary vk K j} {W V V' : ModelSpace vk K} (c : PresentationChain F V) (hW : F.IsAdmissibleBlowup W)
    (hVW : IsOpenSubspace V W) (hinv : F.G.IsCoveredByHomogeneousCharts V) (hVv : IsSeparatedVariety V) (hV' : IsSeparatedVariety V') (heqv : IsEquivariant c V')
    (π' : IdealSheaf vk K) {m : PresentationFamily V} (hm : m ∈ c.M) {R R₀ : Subalgebra vk.integer K} (hR : R ∈ V') (hR₀ : R₀ ∈ V)
    (hd : Dominates R R₀) {q : LocalPresentation vk K} (hq : q ∈ m.presentationsAt R) (hU : IsUnitIn R q.T)
    (h1 : π' R ⊆ radical R (pullback F.X F.π R)) (h2 : ∃ f ∈ π' R, f ≠ 0) (h3 : HasLogCoordinates (pullback F.X F.π) R)
    (h4 : pullback F.X F.π R ⊆ radical R (π' R)) : LogSubmersive π' R (expansionOfList [c.tor, q]) := by
  set π := pullback F.X F.π with hπdef
  have hRpt : IsPoint R := by obtain ⟨A, hA, hRA, _⟩ := hV.pt hV' hR; exact ⟨A, hA, hRA⟩
  have hRloc : IsLocalSubalgebra R := (hB.pt hRpt).1
  have hq0 : q ∈ m.presentationsAt R₀ := by rw [← hCh.at_dom m hVv hR₀ hRloc hd]; exact hq
  have hTA : q.T ∈ R₀ := by
    obtain ⟨i, rfl, R₁, hR₁, hd1⟩ := hq0
    exact hd1.1 (le_of_mem_spec hB hR₁ ((m.chart i).2.2.1.1))
  have hU0 : IsUnitIn R₀ q.T := by
    by_contra h
    exact (hd.2 ⟨hTA, h⟩).2 hU
  obtain ⟨c0, a, hdet⟩ := c.unit m hm R₀ hR₀ q hq0 hU0
  obtain ⟨C1⟩ := h3
  have hradeq : radical R (π' R) = radical R (π R) := Set.Subset.antisymm (radical_subset_of_subset_radical h1) (radical_subset_of_subset_radical h4)
  have hbd : ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧ radical R (π' R) = radical R {algebraMap k K ϖ} := by
    obtain ⟨ϖ, g1, g2, g3⟩ := C1.bdry
    exact ⟨ϖ, g1, g2, hradeq.trans g3⟩
  have hgood' : HasLogCoordinates π' R := ⟨{ C1 with bdry := hbd }⟩
  have hkt : MapsCoeffsInto c.tor.τ R := heqv R hR c.tor (Or.inl rfl)
  have hkq : MapsCoeffsInto q.τ R := heqv R hR q (Or.inr ⟨m, hm, hq⟩)
  obtain ⟨τ, hτ, hτm⟩ := hSA.word_hom [c.tor, q]
  have hlevw : MapsFieldOfDefinitionToPowerSeries vk ⇑τ := ScalesByUnit.mapsFieldOfDefinitionToPowerSeries_torus_cons c hm hq τ hτ
  have hτf : (τ : K → MvPowerSeries (expansionOfList [c.tor, q]).σ K) = (expansionOfList [c.tor, q]).τ := funext hτ
  have hkτ : MapsCoeffsInto τ R := by
    rw [hτf]
    refine hSA.word_keeps _ (zero_mem R) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hkt
    · exact hkq
  have hπ0 : π R₀ ⊆ R₀ := pullback_subset_of_mem hI hM hV hW hVW hR₀
  have hπR : π R = span R (π R₀) := pullback_eq_span_of_dominates hI hM hW hVW hVv hR₀ hRloc hd
  have hπsub : π R ⊆ R := by rw [hπR]; exact span_subset_of_subset (hπ0.trans hd.1)
  have hkrad : ∀ p, IsMember c R p → MapsCoeffsInto p.τ R → MapsCoeffsInto p.τ (radical R (π R)) := fun p hp hkp =>
    hK.krad p.τ hkp hπsub (hCh.mono_eqv c hW hVW hinv R hRpt ⟨R₀, hR₀, hd⟩ p hp hkp).1
  have hkτr : MapsCoeffsInto τ (radical R (π R)) := by
    rw [hτf]
    refine hSA.word_keeps _ ⟨zero_mem R, 1, by rw [pow_one]; exact zero_mem (Submodule.span R (π R))⟩ ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hkrad _ (Or.inl rfl) hkt
    · exact hkrad _ (Or.inr ⟨m, hm, hq⟩) hkq
  have hcoef : ∀ f ∈ π' R, HasCoeffsIn (radical R (π' R)) (τ f) := by
    intro f hf
    rw [hradeq]
    exact hkτr f (h1 hf)
  have hR₀pt : IsPoint R₀ := by obtain ⟨A, hA, hRA, _⟩ := hV.pt hVv hR₀; exact ⟨A, hA, hRA⟩
  have hmono : ∀ b ∈ c0.monoid, b.1 ≠ 0 → monomialTerm c0.e b ∈ monomials π' R := by
    intro b hb hb0
    have hM := (hTermMemMonomialsAndNonUnitIff K π R₀ hR₀pt hπ0 c0 b hb hb0).1
    refine ⟨hd.1 hM.1, hM.2.1, ?_⟩
    refine h1.trans (radical_subset_of_subset_radical ?_)
    rw [hπR]
    refine span_subset_radical ?_
    exact hM.2.2.trans (radical_subset_radical_of_le hd.1)
  have hy : ∀ i, c0.y i ∈ R := fun i => by
    have h5 : c0.y i ∈ span R₀ ({f | ∃ q ∈ polytopeMonoid vk c0.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c0.t ∧ f = monomialTerm c0.e q} ∪
        Set.range c0.y) :=
      Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    rw [← c0.maxl] at h5
    exact hd.1 h5.1
  have hWm : ∀ i, c0.W i ∈ R := fun i => by
    have hX : IsPrimitive vk (MvPolynomial.X i : MvPolynomial (Fin c0.d) k) := by
      classical
      refine ⟨fun m => ?_, Finsupp.single i 1, by simp [MvPolynomial.coeff_X]⟩
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    have h5 := c0.res.1 (MvPolynomial.X i) hX
    rw [MvPolynomial.aeval_X] at h5
    exact hd.1 h5.1
  have he : ∀ i, ∃ m ∈ monomials π' R, ∃ m' ∈ monomials π' R, (c0.e i : K) = m / m' := by
    intro i
    obtain ⟨c₀, hc₀, hq₀⟩ := LogSubmersiveTaylorSubstitution.exists_ne_zero_mem_polytopeMonoid (vk := vk) c0.t (Pi.single i 1)
    obtain ⟨c₁, hc₁0, hc₁1, hq₁⟩ : ∃ c₁ : k, c₁ ≠ 0 ∧ vk c₁ ≤ 1 ∧ (c₁, (Pi.single i 1 : Fin c0.r → ℤ)) ∈ polytopeMonoid vk c0.t := by
      rcases le_total (vk c₀) 1 with h | h
      · exact ⟨c₀, hc₀, h, hq₀⟩
      · refine ⟨1, one_ne_zero, by simp, ?_⟩
        have := PolytopeMonoids.integral_mul_mem_polytopeMonoid hq₀ (c' := c₀⁻¹) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
        rwa [inv_mul_cancel₀ hc₀] at this
    have hq₂ : (c₁, (0 : Fin c0.r → ℤ)) ∈ polytopeMonoid vk c0.t := PolytopeMonoids.const_mem_polytopeMonoid hc₁1
    refine ⟨_, hmono _ hq₁ hc₁0, _, hmono _ hq₂ hc₁0, ?_⟩
    have hc₁K : algebraMap k K c₁ ≠ 0 := (map_ne_zero _).2 hc₁0
    have hp : ((∏ j, c0.e j ^ (Pi.single i (1 : ℤ) : Fin c0.r → ℤ) j : Kˣ) : K) = (c0.e i : K) := by
      rw [Fintype.prod_eq_single i fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero], Pi.single_eq_same, zpow_one]
    simp only [monomialTerm, hp, Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one]
    rw [mul_div_cancel_left₀ _ hc₁K]
  let ε : (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let x : (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) → K := Sum.elim (fun i => (c0.e i : K)) (Sum.elim c0.y c0.W)
  have hx : ∀ i, if ε i then ∃ m ∈ monomials π' R, ∃ m' ∈ monomials π' R, x i = m / m' else x i ∈ R := by
    rintro (i | i | i)
    · simpa [ε, x] using he i
    · simpa [ε, x] using hy i
    · simpa [ε, x] using hWm i
  have htr : Algebra.trdeg k K = (Fintype.card (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) : ℕ) := by
    rw [c0.dim]; simp [Fintype.card_sum, add_assoc]
  have hmat : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i))) =
      Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
        (Sum.elim (fun i => C ((c0.e i : K)⁻¹) * (expansionOfList [c.tor, q]).τ (c0.e i))
          (Sum.elim (fun i => (expansionOfList [c.tor, q]).τ (c0.y i)) (fun i => (expansionOfList [c.tor, q]).τ (c0.W i))) i) := by
    ext i l
    rcases i with i | i | i <;> simp [ε, x, hτ]
  refine hSubm π' R (expansionOfList [c.tor, q]) τ x ε a hRpt hgood' (h1.trans radical_subset) h2 hτ hτm hlevw hkτ hcoef htr hx ?_
  rw [hmat]
  exact isUnitIn_mono hd.1 hdet

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToEquivariant
