import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralReparametrization
import Desingularization.SemistableReduction.LogChartAlgebra.MulIntegralUnitSeries
import Desingularization.Statements
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem exists_submatrix_det_isUnit_of_mul_eq_one {κ : Type*} [Field κ] {n N : ℕ} (A : Matrix (Fin n) (Fin N) κ)
    (B : Matrix (Fin N) (Fin n) κ) (h : A * B = 1) : ∃ J : Fin n ↪ Fin N, IsUnit (A.submatrix id J).det := by
  classical
  have hspan : Submodule.span κ (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    intro x
    refine ⟨B.mulVec x, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' κ (A.col : Fin N → Fin n → κ)
  rw [hspan] at hsp
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = n := by
    have bs := Module.Basis.mk hli hsp.ge
    have := Module.finrank_eq_card_basis bs
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let eι : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨eι.toEmbedding.trans ⟨a, ha⟩, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  have hcol : (A.submatrix id (eι.toEmbedding.trans ⟨a, ha⟩)).col = (A.col ∘ a) ∘ eι := by
    funext t i
    rfl
  rw [hcol]
  exact hli.comp eι eι.injective

private lemma isUnitIn_coe_iff_isUnit {k K : Type u} [Field k] [Field K] [Algebra k K]
    (S : Subalgebra k K) (x : S) :
    Desingularization.LogRegularModels.IsUnitIn S (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, hx0, hxinv⟩
    have h1 : x * ⟨(x : K)⁻¹, hxinv⟩ = 1 := Subtype.ext (by simp [hx0])
    exact ⟨⟨x, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    have h1 : ((u : S) : K) * (((u⁻¹ : Sˣ) : S) : K) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    refine ⟨(u : S).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact ((u⁻¹ : Sˣ) : S).2

private lemma mul_mem_span_subalgebra {k K : Type u} [Field k] [Field K] [Algebra k K]
    {S : Subalgebra k K} (M : Submodule S K) {s x : K} (hs : s ∈ S) (hx : x ∈ M) : s * x ∈ M := by
  have := M.smul_mem (⟨s, hs⟩ : S) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem freeOfLogChartNonUnits (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.FreeOfLogChartNonUnits k := by
  classical
  intro K _ _ π A S r c d c' e Q y W a₀ b hchart hSA hπS hsnc hy
  have hchart' := hchart
  obtain ⟨hAff, -, -, -, ⟨hPA, -⟩, -, ha₀, -, hradA⟩ := hchart'
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S := ⟨A, hAff, hSA⟩
  obtain ⟨C, hC⟩ := hsnc
  have hCs : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C := hC
  have hAS : A ≤ S := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hSA
  have hSA' := hSA
  obtain ⟨p, hp, hSp⟩ := hSA'
  
  obtain ⟨τ, hτ, hτA⟩ := ((LogCharts.LogChartProperties.logChartTaylorExistsUnique k) K π A r c d e Q y W a₀ hchart).1 1
  have h0 : ∀ f : K, MvPowerSeries.constantCoeff (τ f) = f := hτ.1
  have hτS : ∀ f ∈ S, HasCoeffsIn (S : Set K) (τ f) := by
    have := hp
    rw [hSp]
    exact LogCharts.LogCoordinates.hasCoeffsIn_localization A p τ h0 (hτA (one_mem A))
  
  let N : Submodule S K := Submodule.span S (Set.range (fun i => (C.e i : K)) ∪ Set.range C.y)
  have hN : LogRegularModels.nonUnits S = (N : Set K) :=
    SncLogCoordProperties.nonunits_eq_spanIn C hCs
  have hNS : ∀ x ∈ N, x ∈ S := by
    intro x hx
    have hx' : x ∈ LogRegularModels.nonUnits S := by rw [hN]; exact hx
    exact hx'.1
  have heN : ∀ i, (C.e i : K) ∈ N := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hyN : ∀ j, C.y j ∈ N := fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have heS : ∀ i, (C.e i : K) ∈ S := fun i => hNS _ (heN i)
  have hCyS : ∀ j, C.y j ∈ S := fun j => hNS _ (hyN j)
  
  obtain ⟨D, hDeq⟩ : ∃ D : Fin c' → Derivation k K K, ∀ l,
      D l = LogCharts.LogCoordinates.linearCoeffDerivation τ h0 (Sum.inr (Sum.inl (b l))) :=
    ⟨fun l => LogCharts.LogCoordinates.linearCoeffDerivation τ h0 (Sum.inr (Sum.inl (b l))), fun _ => rfl⟩
  have hDapp : ∀ l f, D l f =
      MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inl (b l)) : Fin r ⊕ Fin c ⊕ Fin d) 1) (τ f) := by
    intro l f
    rw [hDeq]
    rfl
  have hDS : ∀ l, ∀ f ∈ S, D l f ∈ S := by
    intro l f hf
    rw [hDapp]
    exact hτS f hf _
  have hDy : ∀ l l', D l' (y (b l)) = if l = l' then 1 else 0 := by
    intro l l'
    rw [hDeq, LogCharts.LogCoordinates.linearCoeffDerivation_apply_y hτ]
    by_cases h : l = l'
    · subst h
      simp
    · have hb : b l' ≠ b l := fun hh => h (b.injective hh).symm
      simp [hb, h]
  
  have hgA : LogCharts.laurentMonomial e a₀ ∈ A :=
    hPA (LogCharts.HomogeneousComponents.laurentMonomial_mem_monomialSubalgebra e y W ha₀)
  have hgS : LogCharts.laurentMonomial e a₀ ∈ S := hAS hgA
  have hg0 : LogCharts.laurentMonomial e a₀ ≠ 0 := LogCharts.HomogeneousComponents.laurentMonomial_ne_zero e a₀
  have hgcoeff : HasCoeffsIn (LogRegularModels.spanIn S {LogCharts.laurentMonomial e a₀})
      (τ (LogCharts.laurentMonomial e a₀)) := by
    obtain ⟨G, -, hG⟩ := LogCharts.LogCoordinates.prod_zpow_mem_integralTaylorFactorSubgroup hτ a₀
    have hτg : τ (LogCharts.laurentMonomial e a₀) =
        MvPowerSeries.C (LogCharts.laurentMonomial e a₀) * MvPowerSeries.map (Int.castRingHom K) G := hG
    intro n
    rw [hτg, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, SncLogCoordProperties.mem_spanIn_singleton_iff]
    refine ⟨(Int.castRingHom K) (MvPowerSeries.coeff n G), ?_, mul_comm _ _⟩
    rw [eq_intCast]
    exact intCast_mem S _
  have hDe : ∀ l i, D l (C.e i : K) ∈ N := by
    intro l i
    have hrad : LogCharts.laurentMonomial e a₀ ∈ LogRegularModels.radical S {(C.e i : K)} := by
      have h1 : LogCharts.laurentMonomial e a₀ ∈ LogRegularModels.radical S (π S) := by
        rw [hradA S hSA]
        refine ⟨hgS, 1, ?_⟩
        rw [pow_one, SncLogCoordProperties.mem_spanIn_singleton_iff]
        exact ⟨1, one_mem S, (one_mul _).symm⟩
      rw [SncLogCoordProperties.radical_eq_radical_prod C hCs] at h1
      obtain ⟨-, n, hn⟩ := h1
      refine ⟨hgS, n, ?_⟩
      rw [SncLogCoordProperties.mem_spanIn_singleton_iff] at hn ⊢
      obtain ⟨a, ha, han⟩ := hn
      refine ⟨a * ∏ j ∈ Finset.univ.erase i, (C.e j : K),
        S.mul_mem ha (Subalgebra.prod_mem S fun j _ => heS j), ?_⟩
      rw [han, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hpres := (LogCharts.LogChartProperties.taylorPreservesMonomialDivisor k) K S hpt τ
      (LogCharts.laurentMonomial e a₀) (C.e i : K) h0 hτS hgS hg0 hgcoeff (heS i) (Units.ne_zero _) hrad
    have hc := hpres (Finsupp.single (Sum.inr (Sum.inl (b l))) 1)
    rw [← hDapp, SncLogCoordProperties.mem_spanIn_singleton_iff] at hc
    obtain ⟨a, ha, hae⟩ := hc
    rw [hae]
    exact mul_mem_span_subalgebra N ha (heN i)
  
  have hy' : ∀ l, y (b l) ∈ Submodule.span S (Set.range (Sum.elim (fun i => (C.e i : K)) C.y)) := by
    intro l
    rw [Set.Sum.elim_range]
    have := hy l
    rw [hN] at this
    exact this
  choose γ hγ using fun l => (Submodule.mem_span_range_iff_exists_fun S).1 (hy' l)
  have hγ' : ∀ l, y (b l) = ∑ i, (γ l (Sum.inl i) : K) * C.e i + ∑ j, (γ l (Sum.inr j) : K) * C.y j := by
    intro l
    rw [← hγ l, Fintype.sum_sum_type]
    simp [Subalgebra.smul_def]
  have hcong : ∀ l l', ((if l = l' then 1 else 0 : K) - ∑ j, (γ l (Sum.inr j) : K) * D l' (C.y j)) ∈ N := by
    intro l l'
    rw [← hDy l l', hγ' l, map_add, map_sum, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hring : ∀ (A1 B1 C1 D1 : K), A1 + B1 + (C1 + D1) - C1 = A1 + B1 + D1 := by intros; ring
    rw [hring]
    refine N.add_mem (N.add_mem ?_ ?_) ?_
    · exact N.sum_mem fun i _ => mul_mem_span_subalgebra N (γ l (Sum.inl i)).2 (hDe l' i)
    · exact N.sum_mem fun i _ => by
        rw [mul_comm]; exact mul_mem_span_subalgebra N (hDS l' _ (γ l (Sum.inl i)).2) (heN i)
    · exact N.sum_mem fun j _ => by
        rw [mul_comm]; exact mul_mem_span_subalgebra N (hDS l' _ (γ l (Sum.inr j)).2) (hyN j)
  
  have hloc : IsLocalRing S :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion.isLocalRing_isNoetherianRing_of_isPoint hpt).1
  have hmem : ∀ x : S, (x : K) ∈ N ↔ x ∈ IsLocalRing.maximalIdeal S := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit, ← SetLike.mem_coe, ← hN]
    change ((x : K) ∈ S ∧ ¬ LogRegularModels.IsUnitIn S (x : K)) ↔ _
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  let ρ := IsLocalRing.residue S
  have hρ : ∀ x : S, ρ x = 0 ↔ (x : K) ∈ N := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, hmem]
  let Bm : Matrix (Fin c') (Fin C.c) (IsLocalRing.ResidueField S) := fun l j => ρ (γ l (Sum.inr j))
  let Em : Matrix (Fin C.c) (Fin c') (IsLocalRing.ResidueField S) :=
    fun j l' => ρ ⟨D l' (C.y j), hDS l' _ (hCyS j)⟩
  have hBE : Bm * Em = 1 := by
    ext l l'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Bm, Em, ← map_mul, ← map_sum]
    have key : ρ ((if l = l' then 1 else 0 : S) -
        ∑ j, γ l (Sum.inr j) * ⟨D l' (C.y j), hDS l' _ (hCyS j)⟩) = 0 := by
      rw [hρ]
      have e1 : (((if l = l' then 1 else 0 : S) -
          ∑ j, γ l (Sum.inr j) * ⟨D l' (C.y j), hDS l' _ (hCyS j)⟩ : S) : K) =
          (if l = l' then 1 else 0 : K) - ∑ j, (γ l (Sum.inr j) : K) * D l' (C.y j) := by
        split_ifs <;> simp
      rw [e1]
      exact hcong l l'
    rw [map_sub, sub_eq_zero] at key
    rw [← key]
    split_ifs <;> simp
  obtain ⟨J, hJ⟩ := exists_submatrix_det_isUnit_of_mul_eq_one Bm Em hBE
  let βJ : Matrix (Fin c') (Fin c') S := fun l t => γ l (Sum.inr (J t))
  have hdetJ : IsUnit βJ.det := by
    have h1 : Bm.submatrix id J = ρ.mapMatrix βJ := by
      ext l t
      rfl
    rw [h1, ← RingHom.map_det] at hJ
    by_contra hnu
    have hm : βJ.det ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hnu)
    rw [← IsLocalRing.residue_eq_zero_iff] at hm
    have : IsUnit (0 : IsLocalRing.ResidueField S) := by
      rw [← hm]
      exact hJ
    exact not_isUnit_zero this
  
  have hcc : c' ≤ C.c := by simpa using Fintype.card_le_of_embedding J
  let T : Finset (Fin C.c) := Finset.univ \ Finset.univ.map J
  have hTcard : T.card = C.c - c' := by
    simp [T, Finset.card_univ_sdiff]
  let Jc := T.orderEmbOfFin hTcard
  have hTrange : ∀ j ∈ T, ∃ t, Jc t = j := by
    intro j hj
    have : j ∈ Set.range Jc := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    exact this
  have hnotT : ∀ j, j ∉ T → ∃ t, J t = j := by
    intro j hj
    simpa [T] using hj
  let ynew : Fin (c' + (C.c - c')) → K := Fin.append (fun l => y (b l)) (fun t => C.y (Jc t))
  let N' : Submodule S K := Submodule.span S (Set.range (fun i => (C.e i : K)) ∪ Set.range ynew)
  have hyT : ∀ j ∈ T, C.y j ∈ N' := by
    intro j hj
    obtain ⟨t, rfl⟩ := hTrange j hj
    refine Submodule.subset_span (Or.inr ⟨Fin.natAdd c' t, ?_⟩)
    simp [ynew, Fin.append_right]
  have hybN' : ∀ l, y (b l) ∈ N' := by
    intro l
    refine Submodule.subset_span (Or.inr ⟨Fin.castAdd (C.c - c') l, ?_⟩)
    simp [ynew, Fin.append_left]
  have heN' : ∀ i, (C.e i : K) ∈ N' := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hw : ∀ l, ∑ t, (βJ l t : K) * C.y (J t) ∈ N' := by
    intro l
    have hsplit : ∑ t, (βJ l t : K) * C.y (J t) = y (b l) - ∑ i, (γ l (Sum.inl i) : K) * C.e i -
        ∑ j ∈ T, (γ l (Sum.inr j) : K) * C.y j := by
      rw [hγ' l, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map J)), Finset.sum_map]
      simp only [βJ, T]
      ring
    rw [hsplit]
    refine N'.sub_mem (N'.sub_mem (hybN' l) ?_) ?_
    · exact N'.sum_mem fun i _ => mul_mem_span_subalgebra N' (γ l (Sum.inl i)).2 (heN' i)
    · exact N'.sum_mem fun j hj => mul_mem_span_subalgebra N' (γ l (Sum.inr j)).2 (hyT j hj)
  have hMB : βJ⁻¹ * βJ = 1 := Matrix.nonsing_inv_mul βJ hdetJ
  have hyJ : ∀ t0, C.y (J t0) ∈ N' := by
    intro t0
    have key : C.y (J t0) = ∑ l, ((βJ⁻¹ t0 l : S) : K) * ∑ t, (βJ l t : K) * C.y (J t) := by
      have h1 : ∀ t, (((βJ⁻¹ * βJ) t0 t : S) : K) = ∑ l, ((βJ⁻¹ t0 l : S) : K) * (βJ l t : K) := by
        intro t
        rw [Matrix.mul_apply]
        change S.val _ = _
        simp
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← h1, hMB]
      rw [Finset.sum_eq_single t0 (fun t _ ht => by rw [Matrix.one_apply_ne (Ne.symm ht)]; simp)
        (fun h => absurd (Finset.mem_univ _) h), Matrix.one_apply_eq]
      simp
    rw [key]
    exact N'.sum_mem fun l _ => mul_mem_span_subalgebra N' (βJ⁻¹ t0 l).2 (hw l)
  have hNN' : N = N' := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact heN' i
      · by_cases hj : j ∈ T
        · exact hyT j hj
        · obtain ⟨t, rfl⟩ := hnotT j hj
          exact hyJ t
    · rw [Submodule.span_le]
      rintro x (⟨i, rfl⟩ | ⟨m, rfl⟩)
      · exact heN i
      · refine Fin.addCases (fun l => ?_) (fun t => ?_) m
        · have h := hy l
          rw [hN] at h
          simpa [ynew, Fin.append_left] using h
        · simpa [ynew, Fin.append_right] using hyN (Jc t)
  have hmaxl : LogRegularModels.nonUnits S = LogRegularModels.spanIn S
      ((Set.range fun i => (C.e i : K)) ∪ Set.range ynew) := by
    rw [hN, hNN']
    rfl
  have hdim : Algebra.trdeg k K = ((C.r + (c' + (C.c - c')) + C.d : ℕ) : Cardinal) := by
    rw [C.dim, show C.r + (c' + (C.c - c')) + C.d = C.r + C.c + C.d by omega]
  obtain ⟨C', hC', h1, h2, -, hy2⟩ :=
    Desingularization.SemistableReduction.SingularLocusIdeals.exists_isSncLogCoord_of_regularParameters
      (R := S) (πR := π S) C.e ynew C.W hmaxl C.res C.sep hdim
      (SncLogCoordProperties.radical_eq_radical_prod C hCs)
  unfold Desingularization.LogResolution.RegularSystemMonomials.ExtendsToLogCoordinates
  refine ⟨C', ⟨fun l => Fin.cast h2.symm (Fin.castAdd (C.c - c') l), fun l1 l2 h => ?_⟩, hC', fun l => ?_⟩
  · simp only [Fin.ext_iff, Fin.val_cast, Fin.val_castAdd] at h
    exact Fin.ext h
  · show C'.y (Fin.cast h2.symm (Fin.castAdd (C.c - c') l)) = y (b l)
    have hcast : Fin.cast h2 (Fin.cast h2.symm (Fin.castAdd (C.c - c') l)) = Fin.castAdd (C.c - c') l := Fin.ext rfl
    rw [hy2, hcast]
    show ynew (Fin.castAdd (C.c - c') l) = y (b l)
    simp [ynew]

end Desingularization.LogResolution.RegularSystemMonomials
