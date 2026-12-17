import Foliation.AllRanks.Local.TowerCharts.LocalRingLemmas
namespace Foliation.AllRanks.Local.TowerCharts end Foliation.AllRanks.Local.TowerCharts

universe u

namespace Foliation.AllRanks.Local.TowerCharts.GaloisDescent

open IsLocalRing Statement.RationalCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

section Tau

theorem exists_algEquiv_lift (hV : D.IsValidWithoutGoodOrDensity n ρ) (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) :
    ∃ τ : E ≃ₐ[D.K] E, ∀ x : C.chartGaloisExtension, τ (x : E) = ((g x : C.chartGaloisExtension) : E) := by
  have := hV.isAlgClosed
  have := hV.isAlgebraic
  have := normal_of_isAlgClosed_of_isAlgebraic D.K E
  exact ⟨g.liftNormal E, fun x => g.liftNormal_commutes E x⟩

variable (C) in
open Classical in

noncomputable def _root_.Foliation.AllRanks.Local.TowerCharts.galoisLift (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) : E ≃ₐ[D.K] E :=
  if h : ∃ τ : E ≃ₐ[D.K] E, ∀ x : C.chartGaloisExtension, τ (x : E) = ((g x : C.chartGaloisExtension) : E) then h.choose else AlgEquiv.refl

theorem galoisLift_apply (hV : D.IsValidWithoutGoodOrDensity n ρ) (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ C.chartGaloisExtension) :
    galoisLift C g z = ((g ⟨z, hz⟩ : C.chartGaloisExtension) : E) := by
  have h := exists_algEquiv_lift hV g
  unfold galoisLift
  rw [dif_pos h]
  exact h.choose_spec ⟨z, hz⟩

theorem galoisLift_mem_Ktil (hV : D.IsValidWithoutGoodOrDensity n ρ) (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ C.chartGaloisExtension) :
    galoisLift C g z ∈ C.chartGaloisExtension := by
  rw [galoisLift_apply hV g hz]; exact (g ⟨z, hz⟩).2

theorem galoisLift_mul_apply (hV : D.IsValidWithoutGoodOrDensity n ρ) (g h : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ C.chartGaloisExtension) :
    galoisLift C (g * h) z = galoisLift C g (galoisLift C h z) := by
  rw [galoisLift_apply hV _ hz, galoisLift_apply hV g (galoisLift_mem_Ktil hV h hz)]
  have e : (⟨galoisLift C h z, galoisLift_mem_Ktil hV h hz⟩ : C.chartGaloisExtension) = h ⟨z, hz⟩ := Subtype.ext (galoisLift_apply hV h hz)
  rw [e]; rfl

theorem galoisLift_one_apply (hV : D.IsValidWithoutGoodOrDensity n ρ) {z : E} (hz : z ∈ C.chartGaloisExtension) : galoisLift C 1 z = z := by
  rw [galoisLift_apply hV 1 hz]; rfl

theorem galoisLift_inv_galoisLift (hV : D.IsValidWithoutGoodOrDensity n ρ) (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ C.chartGaloisExtension) :
    galoisLift C g⁻¹ (galoisLift C g z) = z := by
  rw [← galoisLift_mul_apply hV _ _ hz, inv_mul_cancel, galoisLift_one_apply hV hz]

theorem galoisLift_galoisLift_inv (hV : D.IsValidWithoutGoodOrDensity n ρ) (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ C.chartGaloisExtension) :
    galoisLift C g (galoisLift C g⁻¹ z) = z := by
  rw [← galoisLift_mul_apply hV _ _ hz, mul_inv_cancel, galoisLift_one_apply hV hz]

theorem galoisLift_apply_of_mem_K (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) {z : E} (hz : z ∈ D.K) : galoisLift C g z = z :=
  (galoisLift C g).commutes ⟨z, hz⟩

theorem galoisLift_algebraMap (g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) (c : k) : galoisLift C g (algebraMap k E c) = algebraMap k E c :=
  galoisLift_apply_of_mem_K g (D.K.algebraMap_mem c)

end Tau

section Kn

variable (C) in

def kummerFieldOverK : IntermediateField D.K E :=
  IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range C.kummerRoots)

theorem mem_adjoinKummerRoots_iff_mem_kummerFieldOverK {z : E} : z ∈ C.adjoinKummerRoots ↔ z ∈ kummerFieldOverK C := Iff.rfl

theorem laurentMonomial_mem_Ktil (b : Fin C.r → ℤ) : C.laurentMonomial b ∈ C.chartGaloisExtension := by
  unfold RationalChart.laurentMonomial
  refine prod_mem fun j _ => zpow_mem ?_ _
  exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))

theorem mem_Ktil_of_pow_chartRootOrder_eq_one {z : E} (hz : z ^ C.chartRootOrder = 1) : z ∈ C.chartGaloisExtension :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inl hz)))

theorem xPrimeE_mem_Ktil (i : Fin C.r) : C.xPrimeE i ∈ C.chartGaloisExtension :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem n_mem_Ktil (i : Fin D.numBoundary) : D.n i ∈ C.chartGaloisExtension :=
  IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))

theorem sigmaE_mem_Ktil (hA : C.MonomialCondition) (i : Fin D.numBoundary) : C.sigmaE i ∈ C.chartGaloisExtension := by
  have h := hA.2.2.2.2.2.2.2.2.2 i
  have hne : C.laurentMonomial (C.boundaryExponent i) ≠ 0 := laurentMonomial_ne_zero hA _
  have : C.sigmaE i = D.n i / C.laurentMonomial (C.boundaryExponent i) := by
    rw [h, mul_div_assoc, div_self hne, mul_one]; rfl
  rw [this]; exact div_mem (GaloisDescent.n_mem_Ktil i) (GaloisDescent.laurentMonomial_mem_Ktil _)

theorem kummerRoots_castAdd (i : Fin C.r) : C.kummerRoots (Fin.castAdd D.numBoundary i) = C.xPrimeE i := by
  simp [RationalChart.kummerRoots, RationalChart.xPrimeE]

theorem kummerRoots_natAdd (i : Fin D.numBoundary) : C.kummerRoots (Fin.natAdd C.r i) = C.sigmaE i := by
  simp [RationalChart.kummerRoots, RationalChart.sigmaE]

theorem kummerRoots_mem_Ktil (hA : C.MonomialCondition) (i : Fin (C.r + D.numBoundary)) : C.kummerRoots i ∈ C.chartGaloisExtension := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [kummerRoots_castAdd]; exact GaloisDescent.xPrimeE_mem_Ktil j
  · rw [kummerRoots_natAdd]; exact GaloisDescent.sigmaE_mem_Ktil hA j

theorem kummerRoots_mem_kummerFieldOverK (i : Fin (C.r + D.numBoundary)) : C.kummerRoots i ∈ kummerFieldOverK C :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)

theorem mem_kummerFieldOverK_of_pow_chartRootOrder_eq_one {z : E} (hz : z ^ C.chartRootOrder = 1) : z ∈ kummerFieldOverK C :=
  IntermediateField.subset_adjoin _ _ (Or.inl hz)

theorem kummerFieldOverK_le_Ktil (hA : C.MonomialCondition) : kummerFieldOverK C ≤ C.chartGaloisExtension := by
  rw [kummerFieldOverK, IntermediateField.adjoin_le_iff]
  rintro z (hz | ⟨i, rfl⟩)
  · exact GaloisDescent.mem_Ktil_of_pow_chartRootOrder_eq_one hz
  · exact kummerRoots_mem_Ktil hA i

variable (C) in

def kummerFieldInKtilde : IntermediateField D.K C.chartGaloisExtension := (kummerFieldOverK C).comap C.chartGaloisExtension.val

theorem mem_kummerFieldInKtilde_iff (x : C.chartGaloisExtension) : x ∈ kummerFieldInKtilde C ↔ (x : E) ∈ kummerFieldOverK C := Iff.rfl

variable (C) in

def kummerGaloisSubgroup : Subgroup (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) := (kummerFieldInKtilde C).fixingSubgroup

theorem galoisLift_apply_of_mem_kummerGaloisSubgroup (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) {h : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension} (hh : h ∈ kummerGaloisSubgroup C) {z : E}
    (hz : z ∈ kummerFieldOverK C) : galoisLift C h z = z := by
  have hzK : z ∈ C.chartGaloisExtension := kummerFieldOverK_le_Ktil hA hz
  rw [galoisLift_apply hV h hzK]
  have := ((IntermediateField.mem_fixingSubgroup_iff _ h).1 hh) ⟨z, hzK⟩ hz
  rw [this]

theorem mem_kummerFieldOverK_of_forall_fixed (hV : D.IsValidWithoutGoodOrDensity n ρ) [FiniteDimensional D.K C.chartGaloisExtension] [IsGalois D.K C.chartGaloisExtension] {z : E}
    (hz : z ∈ C.chartGaloisExtension) (hfix : ∀ h ∈ kummerGaloisSubgroup C, galoisLift C h z = z) : z ∈ kummerFieldOverK C := by
  have : (⟨z, hz⟩ : C.chartGaloisExtension) ∈ IntermediateField.fixedField (kummerGaloisSubgroup C) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f hf
    apply Subtype.ext
    rw [← galoisLift_apply hV f hz, hfix f hf]
  rw [kummerGaloisSubgroup, IsGalois.fixedField_fixingSubgroup] at this
  exact this

theorem mem_K_of_forall_galoisLift_fixed (hV : D.IsValidWithoutGoodOrDensity n ρ) [FiniteDimensional D.K C.chartGaloisExtension] [IsGalois D.K C.chartGaloisExtension] {z : E}
    (hz : z ∈ C.chartGaloisExtension) (hfix : ∀ g, galoisLift C g z = z) : z ∈ D.K := by
  have : (⟨z, hz⟩ : C.chartGaloisExtension) ∈ IntermediateField.fixedField (⊥ : IntermediateField D.K C.chartGaloisExtension).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro f _
    apply Subtype.ext
    rw [← galoisLift_apply hV f hz, hfix f]
  rw [IsGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at this
  obtain ⟨a, ha⟩ := this
  have : (a : E) = z := congrArg Subtype.val ha
  rw [← this]; exact a.2

end Kn

section Norm

variable (C) in

noncomputable def galoisNorm (Hs : Subgroup (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)) [Fintype Hs] (c : E) : E :=
  ∏ h : Hs, galoisLift C (h : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) c

variable (C) in

noncomputable def galoisAverage (Hs : Subgroup (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)) [Fintype Hs] (w : E) : E :=
  (Fintype.card Hs : E)⁻¹ * ∑ h : Hs, galoisLift C (h : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) w

variable {Hs : Subgroup (C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension)} [Fintype Hs]

theorem galoisLift_galoisNorm (hV : D.IsValidWithoutGoodOrDensity n ρ) {c : E} (hc : c ∈ C.chartGaloisExtension) {g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension} (hg : g ∈ Hs) :
    galoisLift C g (galoisNorm C Hs c) = galoisNorm C Hs c := by
  unfold galoisNorm
  rw [map_prod]
  simp_rw [← galoisLift_mul_apply hV _ _ hc]
  exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, hg⟩ : Hs)) _ _ (fun h => rfl)

open Classical in
theorem galoisNorm_eq_mul_prod (hV : D.IsValidWithoutGoodOrDensity n ρ) {c : E} (hc : c ∈ C.chartGaloisExtension) :
    galoisNorm C Hs c = c * ∏ h ∈ (Finset.univ : Finset Hs).erase 1, galoisLift C (h : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension) c := by
  unfold galoisNorm
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Hs))]
  congr 1
  exact galoisLift_one_apply hV hc

theorem galoisLift_galoisAverage (hV : D.IsValidWithoutGoodOrDensity n ρ) {w : E} (hw : w ∈ C.chartGaloisExtension) {g : C.chartGaloisExtension ≃ₐ[D.K] C.chartGaloisExtension} (hg : g ∈ Hs) :
    galoisLift C g (galoisAverage C Hs w) = galoisAverage C Hs w := by
  unfold galoisAverage
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  simp_rw [← galoisLift_mul_apply hV _ _ hw]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : Hs)) _ _ (fun h => rfl)

theorem galoisAverage_eq_of_fixed [CharZero k] {w : E} (hfix : ∀ h ∈ Hs, galoisLift C h w = w) : galoisAverage C Hs w = w := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  unfold galoisAverage
  rw [Finset.sum_congr rfl (fun h _ => hfix h.1 h.2), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

theorem galoisAverage_add (w₁ w₂ : E) : galoisAverage C Hs (w₁ + w₂) = galoisAverage C Hs w₁ + galoisAverage C Hs w₂ := by
  unfold galoisAverage
  simp only [map_add, Finset.sum_add_distrib, mul_add]

theorem galoisAverage_mul_of_fixed {t i : E} (hi : ∀ h ∈ Hs, galoisLift C h i = i) : galoisAverage C Hs (t * i) = galoisAverage C Hs t * i := by
  unfold galoisAverage
  simp only [map_mul]
  rw [Finset.sum_congr rfl (fun h _ => by rw [hi h.1 h.2]), ← Finset.sum_mul, mul_assoc]

theorem galoisAverage_zero : galoisAverage C Hs 0 = 0 := by
  unfold galoisAverage; simp

end Norm

end Foliation.AllRanks.Local.TowerCharts.GaloisDescent
