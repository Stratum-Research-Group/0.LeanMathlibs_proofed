import Mathlib
import Foliation.AllRanks.Local.GoodLocus.PowerSeriesTransversalSplitting
import Foliation.AllRanks.Local.IndEtale.StandardFacts

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts MvPowerSeries CodimOne.PowerSeries CodimOne.ClosedForms

noncomputable section

section Lin

variable {K : Type u} [Field K] [CharZero K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem constantCoeff_pderiv_C_mul (x : K) (f : MvPowerSeries σ K) (j : σ) :
    constantCoeff (MvPowerSeries.pderiv (R := K) j (C x * f)) = x * constantCoeff (MvPowerSeries.pderiv (R := K) j f) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, mvPowerSeries_C_eq_algebraMap,
    Derivation.map_algebraMap, map_zero, MulZeroClass.mul_zero, add_zero, ← mvPowerSeries_C_eq_algebraMap, constantCoeff_C]

theorem linearPartMatrix_comp_coeff (D E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f, D f ∈ maximalIdeal (MvPowerSeries σ K)) (hE : ∀ f, E f ∈ maximalIdeal (MvPowerSeries σ K))
    (i j : σ) : constantCoeff (MvPowerSeries.pderiv (R := K) j (D (E (X i)))) = ∑ l, linearPartMatrix K E i l * linearPartMatrix K D l j := by
  have h1 := sub_linearTerm_mem_sq _ (hE (X i))
  have h2 := derivation_apply_mem_maximalIdeal_sq hD _ h1
  have h3 := constantCoeff_pderiv_of_mem_sq j h2
  rw [map_sub, map_sub, map_sub, sub_eq_zero] at h3
  rw [h3, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mvPowerSeries_C_eq_algebraMap, Derivation.map_algebraMap, MulZeroClass.mul_zero, add_zero,
    ← mvPowerSeries_C_eq_algebraMap, constantCoeff_pderiv_C_mul]
  rfl

theorem linearPartMatrix_lie (D E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f, D f ∈ maximalIdeal (MvPowerSeries σ K)) (hE : ∀ f, E f ∈ maximalIdeal (MvPowerSeries σ K)) :
    linearPartMatrix K ⁅D, E⁆ = linearPartMatrix K E * linearPartMatrix K D - linearPartMatrix K D * linearPartMatrix K E := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  show constantCoeff (MvPowerSeries.pderiv (R := K) j (⁅D, E⁆ (X i))) = _
  rw [Derivation.commutator_apply, map_sub, map_sub, linearPartMatrix_comp_coeff D E hD hE, linearPartMatrix_comp_coeff E D hE hD]

theorem linearPartMatrix_smul (r : MvPowerSeries σ K) (D : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hD : ∀ f, D f ∈ maximalIdeal (MvPowerSeries σ K)) : linearPartMatrix K (r • D) = constantCoeff r • linearPartMatrix K D := by
  ext i j
  show constantCoeff (MvPowerSeries.pderiv (R := K) j (r * D (X i))) = constantCoeff r * constantCoeff (MvPowerSeries.pderiv (R := K) j (D (X i)))
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, (mvPowerSeries_mem_maximalIdeal_iff _).1 (hD (X i)),
    MulZeroClass.zero_mul, add_zero]

theorem linearPartMatrix_add (D E : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) :
    linearPartMatrix K (D + E) = linearPartMatrix K D + linearPartMatrix K E := by
  ext i j
  show constantCoeff (MvPowerSeries.pderiv (R := K) j (D (X i) + E (X i))) = _
  rw [map_add, map_add]; rfl

theorem linearPartMatrix_zero : linearPartMatrix K (0 : Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) = 0 := by
  ext i j
  show constantCoeff (MvPowerSeries.pderiv (R := K) j (0 : MvPowerSeries σ K)) = 0
  simp

theorem linearPartMatrix_sum {q : ℕ} (c : Fin q → MvPowerSeries σ K) (b : Fin q → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K))
    (hb : ∀ k f, b k f ∈ maximalIdeal (MvPowerSeries σ K)) :
    linearPartMatrix K (∑ k, c k • b k) = ∑ k, constantCoeff (c k) • linearPartMatrix K (b k) := by
  have : ∀ s : Finset (Fin q), linearPartMatrix K (∑ k ∈ s, c k • b k) = ∑ k ∈ s, constantCoeff (c k) • linearPartMatrix K (b k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [linearPartMatrix_zero]
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, linearPartMatrix_add, ih, linearPartMatrix_smul _ _ (hb k)]
  exact this _

end Lin

theorem jordanSemisimple_sum_of_linear {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V] (W : Submodule K (Module.End K V))
    (js : Module.End K V → Module.End K V)
    (hlin : ∀ x ∈ W, ∀ y ∈ W, ∀ a b : K, js (a • x + b • y) = a • js x + b • js y)
    {q : ℕ} (g : Fin q → K) (x : Fin q → Module.End K V) (hx : ∀ j, x j ∈ W) :
    js (∑ j, g j • x j) = ∑ j, g j • js (x j) := by
  have h0 : js 0 = 0 := by
    have := hlin 0 W.zero_mem 0 W.zero_mem 0 0
    simpa using this
  have : ∀ s : Finset (Fin q), js (∑ j ∈ s, g j • x j) = ∑ j ∈ s, g j • js (x j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      have hmem : ∑ j ∈ s, g j • x j ∈ W := W.sum_mem fun j _ => W.smul_mem _ (hx j)
      have := hlin (x k) (hx k) _ hmem (g k) 1
      rw [one_smul, one_smul] at this
      rw [this, ih]
  exact this _

theorem linearPartMatrix_basis_commute_indep_of_jordan_facts (hEL2i : IndEtale.LieSubalgebraWithoutNilpotentsIsAbelian.{u, max u v}) (hEL2ii : IndEtale.JordanPartsLinearOnCommutingFamily.{u, max u v}) :
    PowerSeriesStronglyGoodActionFaithfulAbelian.{u, v} := by
  intro K _ _ _ σ _ _ TT hinv hM hSG q b hb
  have hSG' := (isStronglyGood_iff_no_nilpotent_linearPartMatrix_combination K σ TT hM q b hb).1 hSG
  set L : Fin q → Matrix σ σ K := fun j => linearPartMatrix K (b j) with hLdef
  have hL : ∀ g : Fin q → K, IsNilpotent (∑ j, g j • L j) → g = 0 := by
    intro g hn
    by_contra h
    exact hSG' g h hn
  have hbm : ∀ k f, b k f ∈ maximalIdeal (MvPowerSeries σ K) := fun k f => hM _ (hb.1 k) f

  have hli : LinearIndependent K L := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have := hL g (by rw [hg]; exact IsNilpotent.zero)
    intro j; rw [this]; rfl

  set gM : Submodule K (Matrix σ σ K) := Submodule.span K (Set.range L) with hgM
  have hbr : ∀ i j, L i * L j - L j * L i ∈ gM := by
    intro i j
    obtain ⟨cc, hcc, -⟩ := hb.2 _ (hinv _ (hb.1 i) _ (hb.1 j))
    have e1 := linearPartMatrix_lie (b i) (b j) (hbm i) (hbm j)
    rw [hcc, linearPartMatrix_sum _ _ hbm] at e1
    have e2 : L i * L j - L j * L i = -(∑ k, constantCoeff (cc k) • L k) := by
      rw [e1, neg_sub]
    rw [e2]
    exact gM.neg_mem (gM.sum_mem fun k _ => gM.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
  have hclosed : ∀ x ∈ gM, ∀ y ∈ gM, x * y - y * x ∈ gM := by
    intro x hx y hy
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hy
    have e : (∑ i, α i • L i) * (∑ j, β j • L j) - (∑ j, β j • L j) * (∑ i, α i • L i) =
        ∑ i, ∑ j, (α i * β j) • (L i * L j - L j * L i) := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul, smul_sub, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    rw [e]
    exact gM.sum_mem fun i _ => gM.sum_mem fun j _ => gM.smul_mem _ (hbr i j)
  have hnilM : ∀ x ∈ gM, IsNilpotent x → x = 0 := by
    intro x hx hn
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
    rw [hL α hn]
    simp

  set φ : Matrix σ σ K ≃ₐ[K] Module.End K (σ → K) := Matrix.toLinAlgEquiv' with hφ
  set gE : Submodule K (Module.End K (σ → K)) := gM.map φ.toLinearMap with hgE
  have memE : ∀ x, x ∈ gE ↔ φ.symm x ∈ gM := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨φ.symm x, h, by simp⟩
  have hnilE : ∀ x : Module.End K (σ → K), IsNilpotent x ↔ IsNilpotent (φ.symm x) := by
    intro x
    constructor
    · intro h; exact h.map φ.symm
    · intro h; simpa using h.map φ
  have hclosedE : ∀ x ∈ gE, ∀ y ∈ gE, x * y - y * x ∈ gE := by
    intro x hx y hy
    rw [memE] at hx hy ⊢
    rw [map_sub, map_mul, map_mul]
    exact hclosed _ hx _ hy
  have hnilE' : ∀ x ∈ gE, IsNilpotent x → x = 0 := by
    intro x hx hn
    rw [memE] at hx
    rw [hnilE] at hn
    have := hnilM _ hx hn
    simpa using congrArg φ this
  have hLE : ∀ j, φ (L j) ∈ gE := fun j => by
    rw [memE, AlgEquiv.symm_apply_apply]; exact Submodule.subset_span ⟨j, rfl⟩
  have hcommE := hEL2i K (σ → K) gE hclosedE hnilE'
  have hcomm : ∀ i j, Commute (L i) (L j) := by
    intro i j
    have := hcommE _ (hLE i) _ (hLE j)
    apply φ.injective
    rw [map_mul, map_mul]
    exact this
  refine ⟨hli, hcomm, ?_⟩

  have hJC : ∀ x : Module.End K (σ → K), ∃ s ∈ Algebra.adjoin K {x}, ∃ n ∈ Algebra.adjoin K {x},
      IsNilpotent n ∧ s.IsSemisimple ∧ x = n + s := by
    intro x
    obtain ⟨n, hn, s, hs, h1, h2, h3⟩ := Module.End.exists_isNilpotent_isSemisimple (f := x)
    exact ⟨s, hs, n, hn, h1, h2, h3⟩
  choose js hjsA n hnA hnN hjsS hxe using hJC
  have hJP : ∀ x : Module.End K (σ → K), IndEtale.IsJordanParts x (js x) (x - js x) := by
    intro x
    have hxn : x - js x = n x := by rw [sub_eq_iff_eq_add]; exact hxe x
    refine ⟨by abel, hjsS x, by rw [hxn]; exact hnN x, ?_⟩
    rw [hxn]
    exact Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hnA x) (fun y hy => by
      rw [Set.mem_singleton_iff] at hy; rw [hy]
      exact (Algebra.commute_of_mem_adjoin_self (hjsA x)).symm)
  have hcommW : ∀ x ∈ gE, ∀ y ∈ gE, Commute x y := fun x hx y hy => hcommE x hx y hy
  have hlin0 := (hEL2ii K (σ → K) gE js (fun x => x - js x) hcommW (fun x _ => hJP x)).1
  have hlin : ∀ x ∈ gE, ∀ y ∈ gE, ∀ a b : K, js (a • x + b • y) = a • js x + b • js y :=
    fun x hx y hy a b => (hlin0 x hx y hy a b).1
  set Ss : Fin q → Matrix σ σ K := fun j => φ.symm (js (φ (L j))) with hSs
  refine ⟨Ss, fun j => ?_, ?_⟩
  · obtain ⟨-, hS, hN, hC⟩ := hJP (φ (L j))
    refine ⟨?_, ?_, ?_⟩
    · have : Matrix.toLin' (Ss j) = js (φ (L j)) := by
        rw [hSs]; exact φ.apply_symm_apply _
      rw [this]; exact hS
    · have : L j - Ss j = φ.symm (φ (L j) - js (φ (L j))) := by
        rw [map_sub, AlgEquiv.symm_apply_apply]
      rw [this]; exact hN.map φ.symm
    · have hxc : Commute (φ (L j)) (js (φ (L j))) := by
        have := (hC.add_right (Commute.refl (js (φ (L j))))).symm
        simpa using this
      have := hxc.map φ.symm
      simpa [hSs] using this
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : js (φ (∑ j, g j • L j)) = 0 := by
      rw [map_sum]
      simp only [map_smul]
      rw [jordanSemisimple_sum_of_linear gE js hlin g _ hLE]
      have := congrArg φ hg
      simpa [hSs, map_sum, map_smul] using this
    have h2 := (hJP (φ (∑ j, g j • L j))).2.2.1
    rw [h1, sub_zero] at h2
    have := hL g ((hnilE _).1 h2 |> fun h => by simpa using h)
    intro j; rw [this]; rfl

end

end Foliation.AllRanks.Local.GoodLocus
