import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialParameterSet
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem eq_of_natCast_add_le_add_of_le (X : WithBot ℕ∞) (n rb : ℕ) (h : ((n + rb : ℕ) : WithBot ℕ∞) ≤ X + (rb : WithBot ℕ∞))
    (h' : X ≤ (n : WithBot ℕ∞)) : X = (n : WithBot ℕ∞) := by
  induction X using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h' (by norm_cast)
    | coe k =>
      have h1 : n + rb ≤ k + rb := by exact_mod_cast h
      have h2 : k ≤ n := by exact_mod_cast h'
      have hk : k = n := by omega
      rw [hk]; rfl

theorem coe_prod_zpow_eq_unitMonomial_sum (R : Subalgebra Λ K) {r f : ℕ} (e : Fin r → Kˣ) (g : Fin f → (Fin r → ℤ))
    (u : Fin f → Rˣ) (hu : ∀ i, ((u i : R) : K) = unitMonomial e (g i)) (n : Fin f → ℤ) :
    (((∏ i, u i ^ n i : Rˣ) : R) : K) = unitMonomial e (∑ i, n i • g i) := by
  have hmap : (((∏ i, u i ^ n i : Rˣ) : R) : K) =
      ((Units.map (R.val : R →* K) (∏ i, u i ^ n i) : Kˣ) : K) := rfl
  rw [hmap, map_prod]
  simp only [map_zpow]
  unfold unitMonomial
  rw [prod_zpow_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_zpow_smul]
  congr 1
  apply Units.ext
  rw [Units.coe_map]
  exact hu i

theorem exists_sharp_quotient_and_krullDim_eq (p : ℕ) [Fact p.Prime] (hbb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{u}) (R : Subalgebra Λ K) [IsLocalRing R]
    [IsNoetherianRing R] {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) (y : Fin c → K)
    (hQ : IsToric Q) (hα : IsInterior Q α) (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) (hyR : ∀ j, y j ∈ R)
    (hαN : unitMonomial e α ∈ nonUnitsIn R) (hpR : ∃ x ∈ R, (p : K) = x * unitMonomial e α)
    (hΔ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R (r + c))
    (hU : ∀ ω : Ω[(R ⧸ Ideal.span {(⟨unitMonomial e α, hQR α hα.1⟩ : R)})⁄ℤ],
      ω ∈ Submodule.span (R ⧸ Ideal.span {(⟨unitMonomial e α, hQR α hα.1⟩ : R)})
        (D ℤ (R ⧸ Ideal.span {(⟨unitMonomial e α, hQR α hα.1⟩ : R)}) ''
          (Ideal.Quotient.mk (Ideal.span {(⟨unitMonomial e α, hQR α hα.1⟩ : R)}) '' monomialParameterSet R Q e y))) :
    ∃ (rb f : ℕ) (pb : (Fin r → ℤ) →+ (Fin rb → ℤ)) (σ : (Fin rb → ℤ) →+ (Fin r → ℤ))
      (γ : (Fin r → ℤ) →+ (Fin f → ℤ)) (g : Fin f → (Fin r → ℤ)) (n : ℕ) (y' : Fin n → K),
      rb + f = r ∧ (∀ a, pb (σ a) = a) ∧ (∀ x, x = σ (pb x) + ∑ i, γ x i • g i) ∧
      (∀ i, IsUnitIn R (unitMonomial e (g i))) ∧ Function.Bijective (fun x => (pb x, γ x)) ∧
      (∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b) ∧
      (∀ q ∈ Q, pb q = 0 ↔ IsUnitIn R (unitMonomial e q)) ∧
      IsToric (Q.map pb) ∧ IsSharp (Q.map pb) ∧ IsInterior (Q.map pb) (pb α) ∧
      (∀ a ∈ Q.map pb, unitMonomial (recentredUnits e σ) a ∈ R) ∧ (∀ i, y' i ∈ R) ∧
      nonUnitsIn R = spanIn R ({z | ∃ a ∈ Q.map pb, a ≠ 0 ∧ z = unitMonomial (recentredUnits e σ) a} ∪ Set.range y') ∧
      ringKrullDim (R ⧸ nonUnitMonomialIdeal R (recentredUnits e σ) (Q.map pb)) = (n : WithBot ℕ∞) ∧
      ringKrullDim R = ((rb + n : ℕ) : WithBot ℕ∞) := by
  classical
  have hFQ : unitFace R e Q ≤ Q := unitFace_le (R := R) e Q
  have hface := mem_unitFace_of_add_mem_unitFace (R := R) e hQR
  obtain ⟨rb, f, pb, σ, γ, g, hr, hpσ, hdec, hg, hker, hbij⟩ := exists_splitting_span_face hQ hFQ hface
  have hkerQ : ∀ q ∈ Q, pb q = 0 ↔ q ∈ unitFace R e Q := projection_eq_zero_iff_mem_face hQ hFQ hface pb σ hpσ hker
  have hQbT := isToric_map_projection hQ hFQ hface pb σ hpσ hker
  have hQbS := isSharp_map_projection hQ hFQ hface pb σ hpσ hker
  have hαb := isInterior_map_projection hQ hFQ hface pb σ hpσ hker α hα
  have hgU : ∀ i, IsUnitIn R (unitMonomial e (g i)) := fun i => isUnitIn_unitMonomial_of_mem_span e Q (g i) (hg i)
  have huU : ∀ x, IsUnitIn R (unitMonomial e (∑ i, γ x i • g i)) :=
    fun x => isUnitIn_unitMonomial_of_mem_span e Q _ (sum_smul_mem_span _ g hg (γ x))
  have hebpb := unitMonomial_recentredUnits_projection e pb σ γ g hdec
  have hmem : ∀ a ∈ Q.map pb, unitMonomial (recentredUnits e σ) a ∈ R := by
    rintro _ ⟨q, hq, rfl⟩; rw [hebpb]; exact R.mul_mem (hQR q hq) (huU q).2.2
  have heq : ∀ x, unitMonomial e x = unitMonomial (recentredUnits e σ) (pb x) * unitMonomial e (∑ i, γ x i • g i) := by
    intro x; rw [hebpb, inv_mul_cancel_right₀ (unitMonomial_ne_zero _ _)]
  have hnon : ∀ a ∈ Q.map pb, a ≠ 0 → unitMonomial (recentredUnits e σ) a ∈ nonUnitsIn R := by
    rintro _ ⟨q, hq, rfl⟩ h0
    refine ⟨hmem _ ⟨q, hq, rfl⟩, fun hu => h0 ((hkerQ q hq).2 ⟨hq, ?_⟩)⟩
    rw [heq q]; exact isUnitIn_mul R hu (huU q)
  have hpbα : pb α ≠ 0 := fun h => hαN.2 ((hkerQ α hα.1).1 h).2
  set I := nonUnitMonomialIdeal R (recentredUnits e σ) (Q.map pb) with hIdef
  have hgenI : ∀ a (ha : a ∈ Q.map pb), a ≠ 0 → (⟨unitMonomial (recentredUnits e σ) a, hmem a ha⟩ : R) ∈ I :=
    fun a ha ha0 => Ideal.subset_span ⟨a, ha, ha0, rfl⟩
  have hIm : I ≤ maximalIdeal R := by
    rw [hIdef, nonUnitMonomialIdeal, Ideal.span_le]
    rintro x ⟨a, ha, ha0, hx⟩
    apply LogRegularWeightFiltration.mem_maximalIdeal_of_mem_nonUnitsIn
    have hx' : (x : K) = unitMonomial (recentredUnits e σ) a := hx
    rw [hx']; exact hnon a ha ha0
  haveI : IsLocalRing (R ⧸ I) := isLocalRing_quotient I hIm
  have hαI : (⟨unitMonomial e α, hQR α hα.1⟩ : R) ∈ I := by
    have h1 : (⟨unitMonomial e α, hQR α hα.1⟩ : R) = ⟨unitMonomial (recentredUnits e σ) (pb α), hmem _ ⟨α, hα.1, rfl⟩⟩ *
        ⟨unitMonomial e (∑ i, γ α i • g i), (huU α).1⟩ := Subtype.ext (heq α)
    rw [h1]; exact Ideal.mul_mem_right _ _ (hgenI _ ⟨α, hα.1, rfl⟩ hpbα)
  have hJI : Ideal.span {(⟨unitMonomial e α, hQR α hα.1⟩ : R)} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hαI
  have hpI : ((p : ℕ) : R) ∈ I := by
    obtain ⟨x, hx, hpx⟩ := hpR
    have h1 : ((p : ℕ) : R) = ⟨x, hx⟩ * ⟨unitMonomial e α, hQR α hα.1⟩ := Subtype.ext (by simpa using hpx)
    rw [h1]; exact Ideal.mul_mem_left _ _ hαI
  haveI : Nontrivial (R ⧸ I) := IsLocalRing.toNontrivial
  haveI : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 (by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]; exact hpI)
  letI : Algebra (ZMod p) (R ⧸ I) := (ZMod.castHom (dvd_refl p) (R ⧸ I)).toAlgebra
  haveI := isLocalHom_quotient_mk I hIm
  obtain ⟨_, hchar, d, b, hb, hdim⟩ := hΔ
  have hb' : IsPBasisOfRing p b := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing b).1 hb
  let ψ : ResidueField R →+* ResidueField (R ⧸ I) := ResidueField.map (Ideal.Quotient.mk I)
  have hψb : Function.Bijective ψ := by
    refine ⟨ψ.injective, fun z => ?_⟩
    obtain ⟨w, rfl⟩ := residue_surjective z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨residue R x, ResidueField.map_residue _ _⟩
  let eψ := RingEquiv.ofBijective ψ hψb
  haveI : CharP (ResidueField (R ⧸ I)) p := charP_of_injective_ringHom hψb.1 p
  have hbOb := isPBasisOfRing_map_ringEquiv p eψ b hb'
  let u : Fin f → Rˣ := fun i => ((MonomialIdealExpansion.isUnitIn_iff_isUnit R ⟨_, (hgU i).1⟩).1 (hgU i)).unit
  have hu : ∀ i, ((u i : R) : K) = unitMonomial e (g i) := fun i => rfl
  have hQ0 : ∀ x : R, ∀ q ∈ Q, (x : K) = unitMonomial e q →
      x ∈ I ∨ ∃ n : Fin f → ℤ, x = ((∏ i, u i ^ n i : Rˣ) : R) := by
    intro x q hq hxq
    by_cases h0 : pb q = 0
    · right
      refine ⟨γ q, Subtype.ext ?_⟩
      rw [coe_prod_zpow_eq_unitMonomial_sum R e g u hu, hxq]
      congr 1
      have hd := hdec q
      rw [h0, map_zero, zero_add] at hd
      exact hd
    · left
      have h1 : x = ⟨unitMonomial (recentredUnits e σ) (pb q), hmem _ ⟨q, hq, rfl⟩⟩ *
          ⟨unitMonomial e (∑ i, γ q i • g i), (huU q).1⟩ :=
        Subtype.ext (by rw [hxq]; exact heq q)
      rw [h1]; exact Ideal.mul_mem_right _ _ (hgenI _ ⟨q, hq, rfl⟩ h0)
  have hw := span_D_quotient_eq_top_of_monomial R Q e y hyR I _ hJI hU u hQ0
  obtain ⟨n, x, hnd, hx⟩ := exists_span_eq_maximalIdeal_of_span_D_eq_top p _ hw (fun i => eψ (b i)) hbOb
  have h1 := krullDim_le_quotient_nonUnitMonomialIdeal_add hbb R (Q.map pb) hQbT hQbS (recentredUnits e σ) hmem hnon
  have h2 : ringKrullDim (R ⧸ I) ≤ (n : WithBot ℕ∞) := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)).trans ?_
    rw [← hx]
    have h3 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ I) (Set.finite_range x)
    have h4 : (Set.range x).ncard ≤ n := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ, Nat.card_fin])
    exact_mod_cast h3.trans h4
  obtain ⟨m, hm, hmd⟩ := exists_nat_eq_of_add_eq_coe _ d (r + c) hdim
  have hm1 : (m : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) + (rb : WithBot ℕ∞) := by
    rw [← hm]; exact h1.trans (add_le_add h2 le_rfl)
  have hm2 : m ≤ n + rb := by exact_mod_cast hm1
  have hmn : m = rb + n := by omega
  have hdimOb : ringKrullDim (R ⧸ I) = (n : WithBot ℕ∞) := by
    refine eq_of_natCast_add_le_add_of_le _ n rb ?_ h2
    have h5 : ((n + rb : ℕ) : WithBot ℕ∞) = ringKrullDim R := by rw [hm]; congr 1; omega
    rw [h5]; exact h1
  choose xR hxR using fun i => Ideal.Quotient.mk_surjective (I := I) (x i)
  refine ⟨rb, f, pb, σ, γ, g, n, fun i => ((xR i : R) : K), hr, hpσ, hdec, hgU, hbij, ?_, ?_, hQbT, hQbS, hαb,
    hmem, fun i => (xR i).2, ?_, hdimOb, ?_⟩
  · intro z hz0
    obtain ⟨a, ha, b', hb', rfl⟩ := (mem_span_iff_exists_sub _ z).1 ((hker z).1 hz0)
    exact ⟨a, ha.1, b', hb'.1, (hker a).2 (Submodule.subset_span ha),
      (hker b').2 (Submodule.subset_span hb'), rfl⟩
  · intro q hq; rw [hkerQ q hq]; exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩
  · let T : Set R := {z : R | ∃ a ∈ Q.map pb, a ≠ 0 ∧ (z : K) = ((∏ i, recentredUnits e σ i ^ a i : Kˣ) : K)} ∪
      Set.range xR
    have hST : ({z | ∃ a ∈ Q.map pb, a ≠ 0 ∧ z = unitMonomial (recentredUnits e σ) a} ∪
        Set.range fun i => ((xR i : R) : K)) = Subtype.val '' T := by
      ext z; constructor
      · rintro (⟨a, ha, ha0, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨⟨_, hmem a ha⟩, Or.inl ⟨a, ha, ha0, rfl⟩, rfl⟩
        · exact ⟨xR i, Or.inr ⟨i, rfl⟩, rfl⟩
      · rintro ⟨w, (⟨a, ha, ha0, hw⟩ | ⟨i, rfl⟩), rfl⟩
        · exact Or.inl ⟨a, ha, ha0, hw⟩
        · exact Or.inr ⟨i, rfl⟩
    have hspanT : Ideal.span T = I ⊔ Ideal.span (Set.range xR) := by rw [Ideal.span_union]; rfl
    have hmaxR : maximalIdeal R = I ⊔ Ideal.span (Set.range xR) := by
      apply le_antisymm
      · intro z hz
        have h6 : Ideal.Quotient.mk I z ∈ maximalIdeal (R ⧸ I) := by
          rw [mem_maximalIdeal, mem_nonunits_iff]; intro hu
          exact ((mem_maximalIdeal _).1 hz) (isUnit_of_map_unit _ _ hu)
        rw [← hx] at h6
        have h7 : Ideal.span (Set.range x) = (Ideal.span (Set.range xR)).map (Ideal.Quotient.mk I) := by
          rw [Ideal.map_span, ← Set.range_comp]
          congr 1; ext w; simp [hxR]
        rw [h7, Ideal.mem_quotient_iff_mem_sup] at h6
        rwa [sup_comm]
      · refine sup_le hIm ?_
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
        have h8 : x i ∈ maximalIdeal (R ⧸ I) := hx ▸ Ideal.subset_span ⟨i, rfl⟩
        rw [← hxR i] at h8
        rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]; intro hu
        exact ((mem_maximalIdeal _).1 h8) (hu.map _)
    rw [nonUnitsIn_eq_image_maximalIdeal, hST, MonomialIdealExpansion.spanIn_image, hspanT, ← hmaxR]
  · rw [hm, hmn]

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
