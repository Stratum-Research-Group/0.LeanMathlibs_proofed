import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ComapTiltPrime
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPrimeLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside (coe_ne_zero_of_not_mem mem_localizationAt_iff le_localizationAt)

theorem inv_mem_of_isUnit {Λ Kh : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh] {R : Subalgebra Λ Kh} {x : R}
    (hx : IsUnit x) : (x : Kh)⁻¹ ∈ R := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hx
  have e : (x : Kh) * y = 1 := by exact_mod_cast congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right e]
  exact y.2

section
variable {p : ℕ} [Fact p.Prime] {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh]
  [Algebra Λ Kh] [Field kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
  {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}

def coords (P : ProductDoubleChartOverData F FGh ι X D zc) : ({i // i ∈ P.I} ⊕ {i // i ∉ P.I} ⊕ Fin P.e) → Kh :=
  Sum.elim (fun i => ((P.lam i.1 : D.R) : Kh)) (Sum.elim (fun i => X i.1) (fun k => ((P.phi k : D.R) : Kh)))

def invertedCoordIndices (P : ProductDoubleChartOverData F FGh ι X D zc) : Set ({i // i ∈ P.I} ⊕ {i // i ∉ P.I} ⊕ Fin P.e) :=
  Set.range Sum.inl ∪ Set.range (fun i => Sum.inr (Sum.inl i))

def localizationGenerators (P : ProductDoubleChartOverData F FGh ι X D zc) : Set Kh :=
  (ι '' (zc.A : Set K)) ∪ Set.range (coords P) ∪ (fun i => (coords P i)⁻¹) '' invertedCoordIndices P

theorem embedding_union_subset_generators (P : ProductDoubleChartOverData F FGh ι X D zc) :
    ((fun a : zc.A => ι (a : K)) '' Set.univ ∪
        {x | ∃ i ∈ P.I, x = (P.lam i : Kh) ∨ x = (P.lam i : Kh)⁻¹} ∪ {x | ∃ i ∉ P.I, x = X i ∨ x = (X i)⁻¹} ∪
        Set.range (fun k => ((P.phi k : D.R) : Kh))) ⊆ localizationGenerators P := by
  rintro x (((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩)
  · exact Or.inl (Or.inl ⟨a, a.2, rfl⟩)
  · exact Or.inl (Or.inr ⟨Sum.inl ⟨i, hi⟩, rfl⟩)
  · exact Or.inr ⟨Sum.inl ⟨i, hi⟩, Or.inl ⟨_, rfl⟩, rfl⟩
  · exact Or.inl (Or.inr ⟨Sum.inr (Sum.inl ⟨i, hi⟩), rfl⟩)
  · exact Or.inr ⟨Sum.inr (Sum.inl ⟨i, hi⟩), Or.inr ⟨_, rfl⟩, rfl⟩
  · exact Or.inl (Or.inr ⟨Sum.inr (Sum.inr k), rfl⟩)

theorem baseSubalgebra_le_adjoin_generators (P : ProductDoubleChartOverData F FGh ι X D zc) : P.B₀ ≤ Algebra.adjoin Λ (localizationGenerators P) := by
  rw [P.hB₀]
  exact Algebra.adjoin_mono (embedding_union_subset_generators P)

theorem baseSubalgebra_le_affineRing (P : ProductDoubleChartOverData F FGh ι X D zc) : P.B₀ ≤ D.R := by
  rw [P.hR]
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem embedding_subalgebra_mem_affineRing (P : ProductDoubleChartOverData F FGh ι X D zc) (a : zc.A) : ι (a : K) ∈ D.R :=
  baseSubalgebra_le_affineRing P (by rw [P.hB₀]; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, trivial, rfl⟩))))

theorem generators_union_inv_subset_affineRing (P : ProductDoubleChartOverData F FGh ι X D zc) : localizationGenerators P ∪ {P.h₀⁻¹} ⊆ (D.R : Set Kh) := by
  rintro x (((⟨a, ha, rfl⟩ | ⟨z, rfl⟩) | ⟨z, hz, rfl⟩) | rfl)
  · exact embedding_subalgebra_mem_affineRing P ⟨a, ha⟩
  · rcases z with i | i | k
    · exact (P.lam i.1).2
    · obtain ⟨x, hx, -⟩ := P.unitX i.1 i.2
      simp only [coords, Sum.elim_inl, Sum.elim_inr]
      rw [← hx]
      exact x.2
    · exact (P.phi k).2
  · rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact inv_mem_of_isUnit (P.hlam i.1 i.2).1
    · obtain ⟨x, hx, hu⟩ := P.unitX i.1 i.2
      simp only [coords, Sum.elim_inl, Sum.elim_inr]
      rw [← hx]
      exact inv_mem_of_isUnit hu
  · rw [P.hR]
    exact Algebra.subset_adjoin (Or.inr rfl)

theorem exists_eq_div_not_mem_of_mul_mem (hL : ExistsFractionOfGaussContent.{u}) (P : ProductDoubleChartOverData F FGh ι X D zc) (𝔮 : Ideal D.R) (h𝔮 : 𝔮.IsPrime)
    (x : K) (w : D.R) (hw : w ∉ 𝔮) (hxw : ι x * (w : Kh) ∈ D.R) :
    ∃ a ∈ zc.A, ∃ b ∈ zc.A, ∃ hb : ι b ∈ D.R, (⟨ι b, hb⟩ : D.R) ∉ 𝔮 ∧ x = a / b :=
  hL Λ K Kh ι zc.A _ (coords P) (invertedCoordIndices P) P.h₀ D.R P.indep (baseSubalgebra_le_adjoin_generators P P.h₀B) P.h₀ne
    (by rw [P.hR]; exact Algebra.adjoin_le (Set.union_subset (fun y hy => Algebra.adjoin_mono
      Set.subset_union_left (baseSubalgebra_le_adjoin_generators P hy)) (fun y hy => Algebra.subset_adjoin (Or.inr hy))))
    (generators_union_inv_subset_affineRing P) zc.chart.2.1 𝔮 h𝔮 x w hw hxw

end

section
variable {p : ℕ} [Fact p.Prime] {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh]
  [Algebra Λ Kh] [Field kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
  {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}

def embeddingZariskiChart (P : ProductDoubleChartOverData F FGh ι X D zc) : zc.A →+* D.R :=
  (ι.toRingHom.comp zc.A.val.toRingHom).codRestrict D.R (fun a => embedding_subalgebra_mem_affineRing P a)

def comapZariskiChart (P : ProductDoubleChartOverData F FGh ι X D zc) (𝔮 : Ideal D.R) : Ideal zc.A := 𝔮.comap (embeddingZariskiChart P)

theorem isPrime_comap (P : ProductDoubleChartOverData F FGh ι X D zc) {𝔮 : Ideal D.R} (h : 𝔮.IsPrime) : (comapZariskiChart P 𝔮).IsPrime :=
  Ideal.comap_isPrime _ _

variable {AA : Subalgebra Λ Kh} {𝔭 : Ideal AA} {g : AA} {hg0 : (g : Kh) ≠ 0} {hD : D.R = adjoinInverse AA (g : Kh)}

theorem mem_localizationAt_comap_iff (hL : ExistsFractionOfGaussContent.{u}) (P : ProductDoubleChartOverData F FGh ι X D zc) (h𝔭 : 𝔭.IsPrime) (hg : g ∉ 𝔭) (y : K) :
    y ∈ localizationAt zc.A (comapZariskiChart P (idealAway 𝔭 g hg0 hD)) ↔ MemLocalization 𝔭 (ι y) := by
  have hq := isPrime_idealAway (hg0 := hg0) (hD := hD) h𝔭 hg
  constructor
  · intro hy
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff (isPrime_comap P hq)).1 hy
    rw [map_div₀, div_eq_mul_inv]
    exact memLocalization_mul h𝔭 (memLocalization_of_mem h𝔭 hg hg0 hD (embeddingZariskiChart P a)) (memLocalization_inv_of_not_mem_idealAway (hg0 := hg0) (hD := hD) (x := embeddingZariskiChart P b) hb)
  · rintro ⟨w, a, hw, ha⟩
    have hAD : ∀ z : AA, (z : Kh) ∈ D.R := fun z => by rw [hD]; exact ChartCoordinates.le_adjoinInverse _ _ z.2
    obtain ⟨a', ha', b', hb', hbD, hbq, rfl⟩ := exists_eq_div_not_mem_of_mul_mem hL P _ hq y ⟨w, hAD w⟩
      (not_mem_idealAway_of_not_mem h𝔭 hg hw _) (by rw [ha]; exact hAD a)
    exact (mem_localizationAt_iff (isPrime_comap P hq)).2 ⟨⟨a', ha'⟩, ⟨b', hb'⟩, hbq, rfl⟩

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem not_mem_of_inv_mem_localizationAt {A : Subalgebra Λ K} {q : Ideal A} (hq : q.IsPrime) {y : K} (hy0 : y ≠ 0)
    (hinv : y⁻¹ ∈ localizationAt A q) {a b : A} (hb : b ∉ q) (hy : y = a / b) : a ∉ q := by
  obtain ⟨a', b', hb', hy'⟩ := (mem_localizationAt_iff hq).1 hinv
  intro ha
  have h1 : ((a : K) / b) * ((a' : K) / b') = 1 := by rw [← hy, ← hy', mul_inv_cancel₀ hy0]
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hb'))] at h1
  have e : a * a' = b * b' := Subtype.ext (by push_cast; exact h1)
  exact (hq.mem_or_mem (e ▸ q.mul_mem_right a' ha)).elim hb hb'

theorem coe_ne_zero_of_isUnit {R : Subalgebra Λ K} {x : R} (hx : IsUnit x) : (x : K) ≠ 0 := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hx
  exact left_ne_zero_of_mul_eq_one (show (x : K) * y = 1 by exact_mod_cast congrArg Subtype.val hy)
end

section
variable {p : ℕ} [Fact p.Prime] {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh]
  [Algebra Λ Kh] [Field kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
  {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X}

theorem componentEquation_of_mem_matchedSet (P : ProductDoubleChartOverData F FGh ι X D zc) {k : Fin r} (hk : k ∈ P.I) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation zc P.J P.componentLabel k = (zc.xA (P.μ ⟨k, hk⟩).1 : K) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation ProductDoubleChartOverData.componentLabel
  rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hk]
  rfl

theorem componentEquation_of_not_mem_matchedSet (P : ProductDoubleChartOverData F FGh ι X D zc) {k : Fin r} (hk : k ∉ P.I) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation zc P.J P.componentLabel k = 1 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation ProductDoubleChartOverData.componentLabel
  rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hk]
  rfl

theorem exists_isUnit_componentEquation_mul_eq_coord (P : ProductDoubleChartOverData F FGh ι X D zc) (k : Fin r) :
    ∃ L : D.R, IsUnit L ∧ ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation zc P.J P.componentLabel k) * (L : Kh) = X k := by
  by_cases hk : k ∈ P.I
  · obtain ⟨hu, he, -⟩ := P.hlam k hk
    refine ⟨P.lam k, hu, ?_⟩
    rw [componentEquation_of_mem_matchedSet P hk, he, div_mul_cancel₀ _ (coe_ne_zero_of_isUnit hu)]
  · obtain ⟨x, hx, hu⟩ := P.unitX k hk
    exact ⟨x, hu, by rw [componentEquation_of_not_mem_matchedSet P hk, map_one, one_mul, hx]⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPrimeLocalization
