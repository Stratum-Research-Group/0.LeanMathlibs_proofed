import Desingularization.WeakFactorization.ToricTowers.StageProperties
import Desingularization.WeakFactorization.ToricTowers.DominatedPoints
import Desingularization.WeakFactorization.SimpleNormalCrossings.OfToric
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

private theorem isUnit_of_isUnitIn {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} {f : K} (h : LogRegularModels.IsUnitIn R f) :
    IsUnit (⟨f, h.1⟩ : R) := by
  obtain ⟨hf, hne, hinv⟩ := h
  have h1 : (⟨f, hf⟩ : R) * ⟨f⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [hne])
  exact ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

private theorem isUnitIn_of_isUnit {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} (y : R) (h : IsUnit y) :
    LogRegularModels.IsUnitIn R (y : K) := by
  obtain ⟨v, rfl⟩ := h
  have h1 : ((v : R) : K) * ((v⁻¹ : Rˣ) : R) = 1 := congrArg Subtype.val v.mul_inv
  refine ⟨v.1.2, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  · rw [inv_eq_of_mul_eq_one_right h1]; exact (v⁻¹ : Rˣ).1.2

private theorem residue_trdeg_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) [IsLocalRing R] {d : ℕ} (W : Fin d → K)
    (hW : LogRegularModels.IsResidueTranscendenceBasis R W) :
    Algebra.trdeg k (IsLocalRing.ResidueField R) = d := by
  obtain ⟨h1, h2⟩ := hW
  have hWR : ∀ i, W i ∈ R := fun i => by
    have := h1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    simpa using this.1
  let Wr : Fin d → R := fun i => ⟨W i, hWR i⟩
  let res : R →ₐ[k] IsLocalRing.ResidueField R := IsScalarTower.toAlgHom k R _
  have hvalW : ∀ p : MvPolynomial (Fin d) k, ((MvPolynomial.aeval Wr p : R) : K) = MvPolynomial.aeval W p := by
    intro p
    have : (R.val).comp (MvPolynomial.aeval Wr) = MvPolynomial.aeval W := by
      apply MvPolynomial.algHom_ext; intro i; simp [Wr]
    exact congrArg (fun φ => φ p) this
  have hresW : ∀ p : MvPolynomial (Fin d) k, MvPolynomial.aeval (res ∘ Wr) p = res (MvPolynomial.aeval Wr p) := by
    intro p
    have : res.comp (MvPolynomial.aeval Wr) = MvPolynomial.aeval (res ∘ Wr) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    exact (congrArg (fun φ => φ p) this).symm
  have hind : AlgebraicIndependent k (res ∘ Wr) := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hne
    have hu := h1 p hne
    rw [← hvalW] at hu
    have hu' := isUnit_of_isUnitIn hu
    rw [hresW] at hp
    have hres : IsLocalRing.residue R (MvPolynomial.aeval Wr p) = 0 := hp
    rw [IsLocalRing.residue_eq_zero_iff] at hres
    exact (IsLocalRing.mem_maximalIdeal _).1 hres (by simpa using hu')
  have hle : Algebra.trdeg k (IsLocalRing.ResidueField R) ≤ d := by
    haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (res ∘ Wr))) (IsLocalRing.ResidueField R) := by
      constructor
      intro x
      obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
      by_contra ht
      have hai := (hind.option_iff_transcendental (IsLocalRing.residue R f)).2 ht
      obtain ⟨q, hq0, hq⟩ := h2 f.1 f.2
      let V : Option (Fin d) → R := fun o => o.elim f Wr
      have hvalV : ((MvPolynomial.aeval V q : R) : K) = MvPolynomial.aeval (fun o => o.elim (f : K) W) q := by
        have : (R.val).comp (MvPolynomial.aeval V) = MvPolynomial.aeval (fun o => o.elim (f : K) W) := by
          apply MvPolynomial.algHom_ext; intro o; cases o <;> simp [V, Wr]
        exact congrArg (fun φ => φ q) this
      have hresV : MvPolynomial.aeval (fun o => o.elim (IsLocalRing.residue R f) (res ∘ Wr)) q = res (MvPolynomial.aeval V q) := by
        have : res.comp (MvPolynomial.aeval V) = MvPolynomial.aeval (fun o => o.elim (IsLocalRing.residue R f) (res ∘ Wr)) := by
          apply MvPolynomial.algHom_ext; intro o; cases o <;> simp [V, res, IsLocalRing.ResidueField.algebraMap_eq]
        exact (congrArg (fun φ => φ q) this).symm
      rw [algebraicIndependent_iff] at hai
      apply hq0; apply hai
      rw [hresV]
      show IsLocalRing.residue R _ = 0
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have := isUnitIn_of_isUnit _ hu
      rw [hvalV] at this
      exact hq.2 this
    calc _ ≤ Cardinal.mk (Set.range (res ∘ Wr)) := Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
      _ ≤ d := by
        have := Cardinal.mk_range_le_lift (f := ⇑res ∘ Wr)
        simpa using this
  have hge : (d : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField R) := by
    have := hind.lift_cardinalMk_le_trdeg
    simpa using this
  exact le_antisymm hle hge

private theorem dim_eq_of_logCoordinates {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (R : Subalgebra k K) [IsLocalRing R] (hR : SemistableReduction.BirationalAlgebra.IsPoint R) {πR : Set K}
    (C : LogRegularModels.LogCoordinates R πR) : ringKrullDim R = ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
  haveI := Desingularization.PerfectBaseField.of_perfectField k
  obtain ⟨r, c, d, e, Q, y, W, hfg, hsat, hgen, hmax, hres, hsep, htr, ha0⟩ := C
  obtain ⟨h, d', hh, hd', hsum⟩ :=
    SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k K R (r + c + d) hR htr
  rw [residue_trdeg_eq R W hres] at hd'
  have hdd : d = d' := by exact_mod_cast hd'
  have : h = r + c := by omega
  simp only
  rw [hh, this]

private theorem orthant_facts {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} {πR : Set K} (C : LogRegularModels.LogCoordinates R πR)
    (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    (∀ i, (C.e i : K) ∈ R) ∧ (∀ l, C.y l ∈ R) ∧
    LogRegularModels.nonUnits R =
      LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range C.y) ∧
    ∃ a₀ : Fin C.r → ℤ, (∀ i, 1 ≤ a₀ i) ∧
      LogRegularModels.radical R πR = LogRegularModels.radical R {((∏ i, C.e i ^ a₀ i : Kˣ) : K)} := by
  obtain ⟨r, c, d, e, Q, y, W, hfg, hsat, hgen, hmax, hres, hsep, htr, a₀, ha₀Q, ha₀, hrad⟩ := C
  simp only at hQ ⊢
  have hsQ : ∀ i, (Pi.single i (1 : ℤ) : Fin r → ℤ) ∈ Q := fun i =>
    (hQ _).2 (fun j => by by_cases h : j = i <;> simp [Pi.single_apply, h])
  have hsne : ∀ i, (Pi.single i (1 : ℤ) : Fin r → ℤ) ≠ 0 := by
    intro i h0; have := congrFun h0 i; simp at this
  have hsingle : ∀ i, ((∏ j, e j ^ (Pi.single i (1:ℤ) : Fin r → ℤ) j : Kˣ) : K) = e i := by
    intro i
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have hS1 : ∀ i, (e i : K) ∈ LogRegularModels.nonUnits R := by
    intro i
    rw [hmax]
    exact Submodule.subset_span (Or.inl ⟨Pi.single i 1, hsQ i, hsne i, (hsingle i).symm⟩)
  have hyN : ∀ l, y l ∈ LogRegularModels.nonUnits R := by
    intro l; rw [hmax]; exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  have heR : ∀ i, (e i : K) ∈ R := fun i => (hS1 i).1
  have hyR : ∀ l, y l ∈ R := fun l => (hyN l).1
  refine ⟨heR, hyR, ?_, a₀, ?_, hrad⟩
  · rw [hmax]
    unfold LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f (⟨a, haQ, ha0, rfl⟩ | ⟨l, rfl⟩)
      · have hnn := (hQ a).1 haQ
        obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra h; push Not at h; exact ha0 (funext h)
        have hi1 : 1 ≤ a i := by have := hnn i; omega
        let b : Fin r → ℤ := a - Pi.single i 1
        have hb : ∀ j, 0 ≤ b j := by
          intro j
          by_cases h : j = i
          · subst h; simp [b]; omega
          · simp [b, Pi.single_apply, h]; exact hnn j
        have hbR : ((∏ j, e j ^ b j : Kˣ) : K) ∈ R := by
          rw [Units.coe_prod]
          apply Subalgebra.prod_mem
          intro j _
          rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (hb j), zpow_natCast]
          exact Subalgebra.pow_mem _ (heR j) _
        have hsplit : ((∏ j, e j ^ a j : Kˣ) : K) = ((∏ j, e j ^ b j : Kˣ) : K) * (e i : K) := by
          rw [← hsingle i, ← Units.val_mul, ← Finset.prod_mul_distrib]
          congr 1; apply Finset.prod_congr rfl; intro j _
          rw [← zpow_add]; congr 1; simp [b]
        rw [hsplit]
        have hm : (e i : K) ∈ Submodule.span R (Set.range (fun i => (e i : K)) ∪ Set.range y) :=
          Submodule.subset_span (Or.inl ⟨i, rfl⟩)
        have := Submodule.smul_mem _ (⟨_, hbR⟩ : R) hm
        simpa [Subalgebra.smul_def] using this
      · exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
    · rw [Submodule.span_le]
      rintro f (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨Pi.single i 1, hsQ i, hsne i, (hsingle i).symm⟩)
      · exact Submodule.subset_span (Or.inr ⟨l, rfl⟩)
  · intro i
    obtain ⟨n, hn⟩ := ha₀ (Pi.single i 1) (hsQ i)
    have := (hQ _).1 hn i
    simp at this
    by_contra h
    push Not at h
    nlinarith [show (0:ℤ) ≤ n from Int.natCast_nonneg n]

private theorem logCoord_prime {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
    {R : Subalgebra k K} (hR : SemistableReduction.BirationalAlgebra.IsPoint R) (hreg : IsRegularLocalRing R)
    {πR : Set K} (C : LogRegularModels.LogCoordinates R πR) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i)
    (i : Fin C.r) : ∃ h : (C.e i : K) ∈ R, (Ideal.span {(⟨C.e i, h⟩ : R)}).IsPrime := by
  obtain ⟨heR, hyR, hmax, -⟩ := orthant_facts C hQ
  haveI : IsRegularLocalRing R := hreg
  haveI : IsLocalRing R := IsRegularLocalRing.toIsLocalRing
  let z : Fin (C.r + C.c) → K := Fin.append (fun i => (C.e i : K)) C.y
  have hz : ∀ j, z j ∈ R := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · simp [z, heR]
    · simp [z, hyR]
  have hrange : Set.range z = Set.range (fun i => (C.e i : K)) ∪ Set.range C.y := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · exact Or.inl ⟨i, by simp [z]⟩
      · exact Or.inr ⟨l, by simp [z]⟩
    · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨Fin.castAdd _ i, by simp [z]⟩
      · exact ⟨Fin.natAdd _ l, by simp [z]⟩
  obtain ⟨-, hp, -⟩ := WallCharts.ToricLogCharts.regular_parameters_prime R z hz
    (by rw [hrange]; exact hmax) hreg (dim_eq_of_logCoordinates R hR C)
  refine ⟨heR i, ?_⟩
  have := hp (Fin.castAdd C.c i)
  simpa [z] using this

private theorem chart_coord_prime {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : ToricChart k K} (hG : GoodChart X) {N : ℕ} {sg : ℤ} {R : Subalgebra k K}
    {D : LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D) :
    IsRegularLocalRing R ∧
      ∀ j, T.coordinate j ≠ 0 ∧ ∃ h : T.coordinate j ∈ R, (Ideal.span {(⟨T.coordinate j, h⟩ : R)}).IsPrime := by
  obtain ⟨-, -, h3⟩ := hG
  obtain ⟨hreg, ⟨d, zz, hzz, hmax, hdim⟩, -⟩ := h3 N sg R D T
  let u : Fin T.UnitIndex.card → K := fun l => T.unit (T.UnitIndex.equivFin.symm l)
  let z : Fin (T.numCoords + (T.UnitIndex.card + d)) → K := Fin.append T.coordinate (Fin.append u zz)
  have hrange : Set.range z = Set.range T.coordinate ∪ Set.range T.unit ∪ Set.range zz := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · exact Or.inl (Or.inl ⟨i, by simp [z]⟩)
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
        · exact Or.inl (Or.inr ⟨T.UnitIndex.equivFin.symm m, by simp [z, u]⟩)
        · exact Or.inr ⟨m, by simp [z]⟩
    · rintro ((⟨i, rfl⟩ | ⟨v, rfl⟩) | ⟨m, rfl⟩)
      · exact ⟨Fin.castAdd _ i, by simp [z]⟩
      · exact ⟨Fin.natAdd _ (Fin.castAdd _ (T.UnitIndex.equivFin v)), by simp [z, u]⟩
      · exact ⟨Fin.natAdd _ (Fin.natAdd _ m), by simp [z]⟩
  have hz : ∀ j, z j ∈ R := by
    intro j
    have hx : z j ∈ LogRegularModels.nonUnits R := by
      rw [hmax, ← hrange]; exact Submodule.subset_span ⟨j, rfl⟩
    exact hx.1
  obtain ⟨hp0, hp, -⟩ := WallCharts.ToricLogCharts.regular_parameters_prime R z hz
    (by rw [hrange]; exact hmax) hreg (by rw [hdim, Nat.add_assoc])
  refine ⟨hreg, fun j => ⟨?_, ?_, ?_⟩⟩
  · have := hp0 (Fin.castAdd _ j); simpa [z] using this
  · have := hz (Fin.castAdd _ j); simpa [z] using this
  · have := hp (Fin.castAdd _ j); simpa [z] using this

private theorem assoc_of_dvd_prod {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {n m : ℕ} (c : Fin n → R) (hc0 : ∀ j, c j ≠ 0) (hcp : ∀ j, (Ideal.span {c j}).IsPrime)
    (E : R) (hE0 : E ≠ 0) (hEp : (Ideal.span {E}).IsPrime) (hdiv : E ∣ (∏ j, c j) ^ m) :
    ∃ j, E ∣ c j ∧ c j ∣ E := by
  have hE : Prime E := (Ideal.span_singleton_prime hE0).1 hEp
  have hc : ∀ j, Prime (c j) := fun j => (Ideal.span_singleton_prime (hc0 j)).1 (hcp j)
  have h1 := hE.dvd_of_dvd_pow hdiv
  obtain ⟨j, -, hj⟩ := (hE.dvd_finsetProd_iff _).1 h1
  refine ⟨j, hj, ?_⟩
  obtain ⟨s, hs⟩ := hj
  rcases (hc j).dvd_or_dvd (show c j ∣ E * s from ⟨1, by rw [mul_one, hs]⟩) with h | h
  · exact h
  · obtain ⟨t, ht⟩ := h
    exfalso
    apply hE.not_isUnit
    have h2 : c j * 1 = c j * (E * t) := by
      rw [mul_one]; nth_rewrite 1 [hs, ht]; ring
    have h3 := mul_left_cancel₀ (hc0 j) h2
    exact isUnit_iff_exists_inv.2 ⟨t, h3.symm⟩

private theorem mem_spanIn_singleton {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {x y : K} : x ∈ LogRegularModels.spanIn R {y} ↔ ∃ a : R, (a : K) * y = x := by
  show x ∈ (Submodule.span R {y} : Set K) ↔ _
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  simp [Subalgebra.smul_def]

private theorem e_assoc_coord {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K]
    {X : ToricChart k K} (hG : GoodChart X) {N : ℕ} {sg : ℤ} {R : Subalgebra k K}
    {D : LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)
    (hR : SemistableReduction.BirationalAlgebra.IsPoint R)
    (C : LogRegularModels.LogCoordinates R (D R)) (hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) (i : Fin C.r) :
    ∃ j, (C.e i : K) ∈ LogRegularModels.spanIn R {T.coordinate j} ∧
      T.coordinate j ∈ LogRegularModels.spanIn R {(C.e i : K)} := by
  obtain ⟨hreg, hc⟩ := chart_coord_prime hG T
  obtain ⟨heR, -, -, a₀, ha₀, hrad⟩ := orthant_facts C hQ
  obtain ⟨hE', hEp⟩ := logCoord_prime hR hreg C hQ i
  choose hc0 hcR hcp using hc
  let c : Fin T.numCoords → R := fun j => ⟨T.coordinate j, hcR j⟩
  let E : R := ⟨C.e i, heR i⟩
  have hprodc : ((∏ j, c j : R) : K) = ∏ j, T.coordinate j := by simp [c]
  have hmem : (∏ j, T.coordinate j) ∈ LogRegularModels.radical R (D R) := by
    rw [T.boundary]
    refine ⟨by rw [← hprodc]; exact (∏ j, c j).2, 1, ?_⟩
    rw [pow_one, mem_spanIn_singleton]
    exact ⟨1, by simp⟩
  rw [hrad] at hmem
  obtain ⟨-, m, hm⟩ := hmem
  obtain ⟨s, hs⟩ := mem_spanIn_singleton.1 hm
  let b : Fin C.r → ℤ := a₀ - Pi.single i 1
  have hb : ∀ j, 0 ≤ b j := by
    intro j
    by_cases h : j = i
    · subst h; simp [b]; have := ha₀ j; omega
    · simp [b, Pi.single_apply, h]; have := ha₀ j; omega
  have hbR : ((∏ j, C.e j ^ b j : Kˣ) : K) ∈ R := by
    rw [Units.coe_prod]
    apply Subalgebra.prod_mem
    intro j _
    rw [Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg (hb j), zpow_natCast]
    exact Subalgebra.pow_mem _ (heR j) _
  have hsingle : ((∏ j, C.e j ^ (Pi.single i (1:ℤ) : Fin C.r → ℤ) j : Kˣ) : K) = C.e i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have hsplit : ((∏ j, C.e j ^ a₀ j : Kˣ) : K) = ((∏ j, C.e j ^ b j : Kˣ) : K) * (C.e i : K) := by
    rw [← hsingle, ← Units.val_mul, ← Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro j _
    rw [← zpow_add]; congr 1; simp [b]
  have hdiv : E ∣ (∏ j, c j) ^ m := by
    refine ⟨s * ⟨_, hbR⟩, ?_⟩
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, hprodc, ← hs, hsplit]
    simp only [E, MulMemClass.coe_mul]
    ring
  have hc0' : ∀ j, c j ≠ 0 := fun j h => hc0 j (congrArg Subtype.val h)
  have hE0 : E ≠ 0 := fun h => (C.e i).ne_zero (congrArg Subtype.val h)
  obtain ⟨j, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := assoc_of_dvd_prod c hc0' hcp E hE0 hEp hdiv
  have h1 := congrArg Subtype.val ht1
  have h2 := congrArg Subtype.val ht2
  simp only [c, E, MulMemClass.coe_mul] at h1 h2
  refine ⟨j, mem_spanIn_singleton.2 ⟨t2, by rw [h2]; ring⟩, mem_spanIn_singleton.2 ⟨t1, by rw [h1]; ring⟩⟩

private theorem spanIn_pair_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {a b a' b' : K} (h1 : a ∈ LogRegularModels.spanIn R {a'}) (h2 : a' ∈ LogRegularModels.spanIn R {a})
    (h3 : b ∈ LogRegularModels.spanIn R {b'}) (h4 : b' ∈ LogRegularModels.spanIn R {b}) :
    LogRegularModels.spanIn R {a, b} = LogRegularModels.spanIn R {a', b'} := by
  unfold LogRegularModels.spanIn at *
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (by simp)) h1
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (by simp)) h3
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (by simp)) h2
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (by simp)) h4

theorem alpha_stage (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.AlphaStep k := by
  unfold AlphaStep
  intro K L _ _ _ _ S T r X D T' hT hsnc hα q
  unfold AnchoredKeyCondition
  intro x hx R hR hdom h1 R0 hR0 hd1 hd2 a ha W hWU hcf hlog
  obtain ⟨hnorm, -, -, hrnc⟩ := (hsnc q.castSucc).1
  obtain ⟨C0, hC0⟩ := hrnc R hR
  have hpt : SemistableReduction.BirationalAlgebra.IsPoint R := isPoint_of_mem_variety k hnorm hR
  obtain ⟨i, i', -, hCR⟩ := hα q R hR h1 C0 hC0
  have hG : GoodChart (S.chamberIndex x) :=
    WallCharts.ToricLogCharts.toric_chart_of_isChartAt k K L _ _ _ S.wallSpace x (S.chamberIndex x) hx
      (chart_at_of_side_ok hT.side_ok hx).1
  obtain ⟨j, hj1, hj2⟩ := e_assoc_coord hG W hpt C0 hC0 i
  obtain ⟨j', hj1', hj2'⟩ := e_assoc_coord hG W hpt C0 hC0 i'
  refine ⟨{Sum.inl j, Sum.inl j'}, ⟨⟨by simp, ?_, ?_⟩, ?_⟩⟩
  · intro l hl l'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp
  · rw [hCR, spanIn_pair_eq hj1 hj2 hj1' hj2']
    congr 1
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      Set.image_insert_eq, Set.image_singleton]
    rfl
  · intro u hu
    simp at hu

end Desingularization.WeakFactorization.ToricTowers
