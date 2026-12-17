import Foliation.AllRanks.Local.LieAlgebroid.ResidueAlgebroidStatements
import Foliation.AllRanks.Local.LieAlgebroid.FoliationLogDerivationBracket

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Foliation.AllRanks.Local.LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem laurentMonomial_zero : laurentMonomial D.n 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_single_add {i : Fin D.numBoundary} (hn : D.n i ≠ 0) (β : Fin D.numBoundary → ℤ) :
    laurentMonomial D.n (Pi.single i 1 + β) = D.n i * laurentMonomial D.n β := by
  unfold laurentMonomial
  have : ∀ b, D.n b ^ ((Pi.single i (1 : ℤ) + β : Fin D.numBoundary → ℤ) b) = (if b = i then D.n i else 1) * D.n b ^ β b := by
    intro b
    by_cases hb : b = i
    · subst hb
      simp only [Pi.add_apply, Pi.single_eq_same, if_true]
      rw [zpow_add₀ hn, zpow_one]
    · simp [Pi.single_apply, hb]
  rw [Finset.prod_congr rfl (fun b _ => this b), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem laurentMonomial_single (i : Fin D.numBoundary) : laurentMonomial D.n (Pi.single i 1) = D.n i := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem isInIsotropyIdeal_of_isHomogeneousDerivation_gradingDegree_ne_zero [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ) {β : Fin D.numBoundary → ℤ} {Y : Derivation k E E}
    (hY : IsFoliationLogDerivation D Y) (htang : PreservesMaxIdeal D Y) (hhom : IsHomogeneousDerivation D β Y) (hβ : gradingDegree D β ≠ 0) : IsInIsotropyIdeal D Y := by
  have hloc := isLocalRing_boundaryNormalization hv
  have hA : ∀ a : D.A, IsInMaximalIdeal D.boundaryNormalization (Y a) := by
    intro a
    have h0 : IsHomogeneousOfDegree D 0 (a : E) := ⟨a, hv.A_subset_K a.2, by rw [laurentMonomial_zero, mul_one]⟩
    have := hhom 0 a h0
    rw [zero_add] at this
    exact isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero hv (hY.2.1 _ (coe_A_mem_boundaryNormalization hv a)) this hβ
  refine ⟨hY, fun z hz => ?_, fun i => ?_⟩
  · obtain ⟨o, hoO, hmax⟩ := hv.isNormalized.2 ⟨z, hz⟩
    obtain ⟨a, b, hb, ho⟩ := exists_fraction_of_mem_O hv.supportPrime_isPrime hoO
    have hzo : IsInMaximalIdeal D.boundaryNormalization (z - o) := (isInMaximalIdeal_iff (D.boundaryNormalization.sub_mem hz o.2)).2 hmax
    have h1 := htang _ hzo
    have hb0 := coe_ne_zero_of_notMem_supportPrime hb
    have hbi := inv_coe_A_mem_boundaryNormalization hv hb
    have h2 : IsInMaximalIdeal D.boundaryNormalization (Y (o : E)) := by
      rw [ho, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      refine isInMaximalIdeal_mul_left (D.boundaryNormalization.pow_mem hbi 2) (isInMaximalIdeal_sub ?_ ?_)
      · exact isInMaximalIdeal_mul_left (coe_A_mem_boundaryNormalization hv b) (hA a)
      · exact isInMaximalIdeal_mul_left (coe_A_mem_boundaryNormalization hv a) (hA b)
    have e : Y z = Y (z - o) + Y o := by rw [map_sub]; ring
    rw [e]; exact isInMaximalIdeal_add h1 h2
  · by_cases hn : D.n i = 0
    · rw [hn, div_zero]; exact isInMaximalIdeal_zero _
    obtain ⟨w, hw, he⟩ := hY.2.2 i
    rw [he, mul_div_cancel_left₀ _ hn]
    have hni : IsHomogeneousOfDegree D (Pi.single i 1) (D.n i) := ⟨1, D.K.one_mem, by rw [laurentMonomial_single, one_mul]⟩
    obtain ⟨k0, hk0, hk⟩ := hhom _ _ hni
    rw [laurentMonomial_single_add hn, he] at hk
    have hw' : w = k0 * laurentMonomial D.n β := by
      have h3 : D.n i * w = D.n i * (k0 * laurentMonomial D.n β) := by rw [hk]; ring
      exact mul_left_cancel₀ hn h3
    exact isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero hv hw ⟨k0, hk0, hw'⟩ hβ

end

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Foliation.AllRanks.Local.LieAlgebroid Splitting in

theorem lieAlgebroidFrameDecomposition : ResidueLieAlgebroidStructure.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hic
  have hv : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  have hstd := hok.isStandardFrame
  have hb := hok.isHomogeneousBasis
  have hloc := isLocalRing_boundaryNormalization hv
  have h15 := Foliation.AllRanks.Local.LieAlgebroid.maxThickTowerDerivationStructure_of_isStandardFramedSetup hstd

  have hC : ∀ (β : Fin D.numBoundary → ℤ) (Y : Derivation k E E), Slicing.IsFoliationLogDerivation D Y → Slicing.IsHomogeneousDerivation D β Y → gradingDegree D β ≠ 0 →
      IsInIsotropyIdeal D Y := fun β Y hY hh hβ => isInIsotropyIdeal_of_isHomogeneousDerivation_gradingDegree_ne_zero hv hY (hic Y hY).1 hh hβ
  refine ⟨fun X hX => ?_, ?_, ?_, ?_, hC⟩

  · obtain ⟨htang, δ, hδ⟩ := hic X hX
    exact ⟨htang, δ, hδ, fun δ' hδ' => Foliation.AllRanks.Local.LieAlgebroid.isResidueDerivation_unique hv hstd hX hδ' hδ⟩

  · have : ∀ a b, ∃ v : Fin ρ → Ω, ∃ c : Fin ρ → E, (∀ m, c m ∈ D.boundaryNormalization) ∧
        ⁅ch.basis a, ch.basis b⁆ = ∑ m, c m • ch.basis m ∧ ∀ m, IsResidue D (c m) (v m) := by
      intro a b
      obtain ⟨c, hc, he⟩ := hb.spans _ (Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_lie hv (hb.inTTxi a) (hb.inTTxi b))
      choose v hv' using fun m => exists_isResidue hv (hc m)
      exact ⟨v, c, hc, he, hv'⟩
    choose cst hcst using this
    exact ⟨cst, fun a b => hcst a b⟩

  · have : ∀ a, ∀ i, ∃ w : Ω, IsResidue D (ch.basis a (D.n i) / D.n i) w :=
      fun a i => exists_isResidue hv (Foliation.AllRanks.Local.LieAlgebroid.apply_boundary_div_mem_boundaryNormalization (hb.inTTxi a) i)
    choose ab hab using this
    exact ⟨ab, hab⟩

  intro anc cst ab hanc hcst hab
  dsimp only
  choose C hCmem hCe hCr using hcst
  have hX := hb.inTTxi

  have hresA : ∀ (j : Fin ρ) (a : D.A), IsResidue D (ch.basis j a) (anc j (D.ρ a)) :=
    fun j a => Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv (hX j) (hanc j) (isResidue_coe_A hv a)

  have hIso : ∀ (Y : Derivation k E E) (g : Fin ρ → Ω), HasResidueCoordinates D ch.basis Y g →
      (IsInIsotropyIdeal D Y ↔ (∑ j, g j • anc j = 0 ∧ ∀ i, ∑ j, g j * ab j i = 0)) := by
    rintro Y g ⟨c, hc, hYe, hr⟩
    have hYq : ∀ i, IsResidue D (Y (D.n i) / D.n i) (∑ j, g j * ab j i) := by
      intro i
      have e : Y (D.n i) / D.n i = ∑ j, c j * (ch.basis j (D.n i) / D.n i) := by
        rw [hYe, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
      rw [e]
      exact isResidue_sum hv _ _ _ fun j _ => isResidue_mul hv (hr j) (hab j i)
    have hYz : ∀ z w, IsResidue D z w → IsResidue D (Y z) ((∑ j, g j • anc j) w) := by
      intro z w hzw
      rw [hYe, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply]
      exact isResidue_sum hv _ _ _ fun j _ => isResidue_mul hv (hr j) (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv (hX j) (hanc j) hzw)
    constructor
    · rintro ⟨-, hmax, hq⟩
      refine ⟨Foliation.AllRanks.Local.LieAlgebroid.boundedDerivation_eq_of_apply_ρ_eq D hstd (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hanc j).1)
        (zero_mem _) fun a => ?_, fun i => eq_zero_of_isResidue_of_isInMaximalIdeal hv (hYq i) (hq i)⟩
      rw [Derivation.zero_apply]
      exact eq_zero_of_isResidue_of_isInMaximalIdeal hv (hYz _ _ (isResidue_coe_A hv a)) (hmax _ (coe_A_mem_boundaryNormalization hv a))
    · rintro ⟨hhat, hab0⟩
      have hY : Slicing.IsFoliationLogDerivation D Y := by
        rw [hYe]; exact Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_sum _ _ fun j _ => Foliation.AllRanks.Local.LieAlgebroid.isFoliationLogDerivation_smul (hc j) (hX j)
      refine ⟨hY, fun z hz => ?_, fun i => ?_⟩
      · obtain ⟨w, hw⟩ := exists_isResidue hv hz
        have := hYz z w hw
        rw [hhat, Derivation.zero_apply] at this
        exact isInMaximalIdeal_of_isResidue_zero hv this
      · have := hYq i
        rw [hab0 i] at this
        exact isInMaximalIdeal_of_isResidue_zero hv this
  refine ⟨fun a b m => isResidue_mem_KT (hCr a b m), fun a i => isResidue_mem_KT (hab a i), fun a => (hanc a).1, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · intro a m
    have h0 : ∑ m, C a a m • ch.basis m = 0 := by rw [← hCe a a, lie_self]
    have := hb.linearIndependent _ h0 m
    have h1 := hCr a a m
    rw [this] at h1
    exact isResidue_unique hv h1 (isResidue_zero hv)

  · intro a b m
    have e : ∑ m, C b a m • ch.basis m = ∑ m, (-C a b m) • ch.basis m := by
      rw [← hCe b a, ← lie_skew, hCe a b, ← Finset.sum_neg_distrib]
      simp only [neg_smul]
    have := congrFun (Foliation.AllRanks.Local.LieAlgebroid.eq_of_sum_smul_derivation_eq hb.linearIndependent e) m
    have h1 := hCr b a m
    rw [this] at h1
    exact isResidue_unique hv h1 (isResidue_neg hv (hCr a b m))

  · intro a b
    refine Foliation.AllRanks.Local.LieAlgebroid.boundedDerivation_eq_of_apply_ρ_eq D hstd ((h15.2.2.2.2.2.2.2.2 _ _ (hanc a).1 (hanc b).1).1)
      (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hanc m).1) fun a0 => ?_
    have hL : IsResidue D (⁅ch.basis a, ch.basis b⁆ (a0 : E)) (⁅anc a, anc b⁆ (D.ρ a0)) := by
      rw [Derivation.commutator_apply, Derivation.commutator_apply]
      exact isResidue_sub hv (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv (hX a) (hanc a) (hresA b a0)) (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv (hX b) (hanc b) (hresA a a0))
    have hR : IsResidue D (⁅ch.basis a, ch.basis b⁆ (a0 : E)) ((∑ m, cst a b m • anc m) (D.ρ a0)) := by
      rw [hCe a b, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply]
      exact isResidue_sum hv _ _ _ fun m _ => isResidue_mul hv (hCr a b m) (hresA m a0)
    exact isResidue_unique hv hL hR

  · intro a b c m
    have hT : ∀ a b c, ⁅⁅ch.basis a, ch.basis b⁆, ch.basis c⁆ =
        ∑ m, ((∑ e, C a b e * C e c m) - ch.basis c (C a b m)) • ch.basis m := by
      intro a b c
      rw [hCe a b, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_lie]
      have e1 : ∀ e, C a b e • ⁅ch.basis e, ch.basis c⁆ = ∑ m, (C a b e * C e c m) • ch.basis m := by
        intro e
        rw [hCe e c, Finset.smul_sum]
        simp only [smul_smul]
      simp only [e1, Finset.sum_sub_distrib, sub_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have hJ := Foliation.AllRanks.Local.LieAlgebroid.derivation_lie_jacobi (ch.basis a) (ch.basis b) (ch.basis c)
    rw [hT a b c, hT b c a, hT c a b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hJ
    simp only [← add_smul] at hJ
    have h0 := hb.linearIndependent _ hJ m
    have hres : ∀ a b c, IsResidue D ((∑ e, C a b e * C e c m) - ch.basis c (C a b m))
        ((∑ e, cst a b e * cst e c m) - anc c (cst a b m)) := fun a b c =>
      isResidue_sub hv (isResidue_sum hv _ _ _ fun e _ => isResidue_mul hv (hCr a b e) (hCr e c m))
        (Foliation.AllRanks.Local.LieAlgebroid.isResidue_apply_of_isResidueDerivation hv (hX c) (hanc c) (hCr a b m))
    have := isResidue_add hv (isResidue_add hv (hres a b c) (hres b c a)) (hres c a b)
    rw [h0] at this
    exact isResidue_unique hv this (isResidue_zero hv)

  · intro Y g hg
    exact hIso Y g hg

  · intro j hj
    have hI := hC _ _ (hX j) (hb.isHomogeneous j) hj
    have hF : HasResidueCoordinates D ch.basis (ch.basis j) (Pi.single j 1) := by
      refine ⟨Pi.single j 1, fun m => ?_, ?_, fun m => ?_⟩
      · by_cases h : m = j
        · subst h; simp only [Pi.single_eq_same]; exact D.boundaryNormalization.one_mem
        · simp only [Pi.single_apply, h, if_false]; exact D.boundaryNormalization.zero_mem
      · simp [Pi.single_apply]
      · by_cases h : m = j
        · subst h; simp only [Pi.single_eq_same]; exact isResidue_one hv
        · simp only [Pi.single_apply, h, if_false]; exact isResidue_zero hv
    obtain ⟨h1, h2⟩ := (hIso _ _ hF).1 hI
    refine ⟨?_, fun i => ?_⟩
    · simpa [Pi.single_apply] using h1
    · simpa [Pi.single_apply] using h2 i

end Foliation.AllRanks.Local.LieAlgebroid
