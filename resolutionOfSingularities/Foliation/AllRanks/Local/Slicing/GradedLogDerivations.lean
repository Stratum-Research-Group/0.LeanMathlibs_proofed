import Foliation.AllRanks.Local.Slicing.SliceGrading
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

section Grade

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem exists_sum_monomials_of_mem_scaledBoundaryField {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {x : E} (hx : x ∈ scaledBoundaryField P.chart P.boundaryScale) :
    ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (g : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → E),
      (∀ c ∈ s, g c ∈ D.K) ∧ x = ∑ c ∈ s, g c * laurentMonomial (scaledBoundary P.chart P.boundaryScale) c := by
  classical
  haveI := hP.1.satisfiesConditionsWithoutDensity.isAlgebraic
  have hzs := zs_ne_zero' P hP
  let χ : Multiplicative (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) →* E :=
    { toFun := fun c => laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Multiplicative.toAdd c)
      map_one' := laurentMonomial_zero' _
      map_mul' := fun a b => laurentMonomial_add hzs _ _ }
  have hx' : x ∈ Algebra.adjoin D.K (Set.range (scaledBoundary P.chart P.boundaryScale)) := by
    have : x ∈ (IntermediateField.adjoin D.K (Set.range (scaledBoundary P.chart P.boundaryScale))).toSubalgebra := hx
    rwa [IntermediateField.adjoin_toSubalgebra] at this
  have hle : Algebra.adjoin D.K (Set.range (scaledBoundary P.chart P.boundaryScale)) ≤
      (AddMonoidAlgebra.lift D.K E (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) χ).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨AddMonoidAlgebra.single (Pi.single b 1) 1, ?_⟩
    show (AddMonoidAlgebra.lift D.K E (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) χ) (AddMonoidAlgebra.single (Pi.single b 1) 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    show laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Pi.single b 1) = scaledBoundary P.chart P.boundaryScale b
    exact laurentMonomial_single_one _ b
  obtain ⟨f, rfl⟩ := hle hx'
  refine ⟨f.coeff.support, fun c => ((f.coeff c : D.K) : E), fun c _ => (f.coeff c).2, ?_⟩
  show (AddMonoidAlgebra.lift D.K E (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) χ) f = _
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.smul_def]
  rfl

theorem mem_scaledBoundaryNormalization_of_sum_homogeneous {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {ι : Type*} (s : Finset ι) (x : ι → Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)
    (y : ι → E) (hy : ∀ i ∈ s, IsHomogeneousForSecondGrading P.chart P.boundaryScale (x i) (y i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, x i - x j ∈ P.gradingLattice → i = j) (hsum : ∑ i ∈ s, y i ∈ scaledBoundaryNormalization P.chart P.boundaryScale) :
    ∀ i ∈ s, y i ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  classical
  have h1 := hP.2.2.1
  have hzs := zs_ne_zero' P hP
  have hK : ∀ c ∈ P.gradingLattice, laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ D.K := fun c hc => (h1.2.2.2.2.1 c).2 hc
  choose! κ hκ hκy using hy
  obtain ⟨t, g, hg, hgs⟩ := h1.2.2.2.2.2.2.1 _ hsum
  let xx : ι ⊕ (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) := Sum.elim x id
  let cf : ι ⊕ (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → E := Sum.elim κ (fun e => -g e)
  have hcf : ∀ i ∈ s.disjSum t, cf i ∈ D.K := by
    rintro (i | e) hi
    · exact hκ i (Finset.inl_mem_disjSum.1 hi)
    · exact D.K.neg_mem (hg e (Finset.inr_mem_disjSum.1 hi)).1
  have hsumL : ∑ i ∈ s.disjSum t, cf i * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (xx i) = 0 := by
    rw [Finset.sum_disjSum]
    simp only [xx, cf, Sum.elim_inl, Sum.elim_inr, id, neg_mul, Finset.sum_neg_distrib]
    rw [← hgs, ← Finset.sum_congr rfl fun i hi => hκy i hi]
    ring
  intro i0 hi0
  have hc := eq_zero_of_sum_mul_laurentMonomial_eq_zero hzs hK h1.2.2.2.2.2.1 _ xx cf hcf hsumL (x i0)
  rw [Finset.sum_disjSum] at hc
  simp only [xx, cf, Sum.elim_inl, Sum.elim_inr, id] at hc
  have hc2 : (∑ i ∈ s, (if x i - x i0 ∈ P.gradingLattice then κ i * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (x i) else 0)) +
      ∑ e ∈ t, (if e - x i0 ∈ P.gradingLattice then -g e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e else 0) = 0 := hc
  clear hc
  have hs1 : ∑ i ∈ s, (if x i - x i0 ∈ P.gradingLattice then κ i * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (x i) else 0) = y i0 := by
    rw [Finset.sum_eq_single i0]
    · rw [sub_self, if_pos P.gradingLattice.zero_mem, hκy i0 hi0]
    · intro i hi hne
      rw [if_neg]
      intro hm
      exact hne (hpw i hi i0 hi0 hm)
    · intro h; exact absurd hi0 h
  rw [hs1] at hc2
  have e2 : y i0 = ∑ e ∈ t, (if e - x i0 ∈ P.gradingLattice then g e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e else 0) := by
    have : ∑ e ∈ t, (if e - x i0 ∈ P.gradingLattice then -g e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e else 0) =
        -∑ e ∈ t, (if e - x i0 ∈ P.gradingLattice then g e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [this] at hc2
    linear_combination hc2
  rw [e2]
  exact sum_mem fun e he => by
    split_ifs
    · exact (hg e he).2
    · exact zero_mem _

theorem derivation_laurentMonomial_div_laurentMonomial_mem_K {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (θ : Derivation k E E) (hθK : ∀ f ∈ D.K, θ f ∈ D.K)
    (c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) : θ (laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ D.K := by
  have h1 := hP.2.2.1
  have hzs := zs_ne_zero' P hP
  have hg : laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ≠ 0 := laurentMonomial_ne_zero hzs c
  obtain ⟨m, hm⟩ : ∃ m, P.gradingExponent = m + 1 := ⟨P.gradingExponent - 1, by have := h1.1; omega⟩
  have hgN : laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ^ P.gradingExponent ∈ D.K := by
    have hM : ((P.gradingExponent : ℤ) • c) ∈ P.gradingLattice := by rw [natCast_zsmul]; exact h1.2.1 c
    have := (h1.2.2.2.2.1 ((P.gradingExponent : ℤ) • c)).2 hM
    rwa [laurentMonomial_zsmul, zpow_natCast] at this
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have e : θ (laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) c =
      θ (laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ^ P.gradingExponent) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ^ P.gradingExponent / (P.gradingExponent : E) := by
    rw [Derivation.leibniz_pow, hm]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    have : ((m + 1 : ℕ) : E) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp
    ring
  rw [e]
  exact D.K.div_mem (D.K.div_mem (hθK _ hgN) hgN) (natCast_mem D.K P.gradingExponent)

theorem isHomogeneousDerivationForSecondGrading_zero_of_preserves_K {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (θ : Derivation k E E) (hθK : ∀ f ∈ D.K, θ f ∈ D.K) :
    P.IsHomogeneousDerivationForSecondGrading 0 θ := by
  intro c z hz
  obtain ⟨k0, hk0, rfl⟩ := hz
  have hzs := zs_ne_zero' P hP
  have hg : laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ≠ 0 := laurentMonomial_ne_zero hzs c
  refine ⟨θ k0 + k0 * (θ (laurentMonomial (scaledBoundary P.chart P.boundaryScale) c) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) c),
    D.K.add_mem (hθK _ hk0) (D.K.mul_mem hk0 (derivation_laurentMonomial_div_laurentMonomial_mem_K P hP θ hθK c)), ?_⟩
  rw [add_zero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Grade

section Frame

set_option synthInstance.maxHeartbeats 200000

theorem derivation_finset_sum_apply' {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M] [Module A M]
    [Module R M] {ι : Type*} (s : Finset ι) (D : ι → Derivation R A M) (x : A) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem exists_points_basis_matrix_isUnit {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (bF : Module.Basis (Fin ρ) D.K D.F) :
    ∃ pt : Fin ρ → D.A, IsUnit (Matrix.of fun i j =>
      ((bF i : D.F) : Derivation k D.K D.K) ⟨(pt j : E), hP.1.satisfiesConditionsWithoutDensity.A_subset_K (pt j).2⟩) := by
  classical
  have hv := hP.1.satisfiesConditionsWithoutDensity
  let vA : D.A → (Fin ρ → D.K) := fun a i => ((bF i : D.F) : Derivation k D.K D.K) ⟨(a : E), hv.A_subset_K a.2⟩
  have htop : Submodule.span D.K (Set.range vA) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set lam : Fin ρ → D.K := fun i => φ (Pi.single i 1) with hlam
    have hφv : ∀ v : Fin ρ → D.K, φ v = ∑ i, lam i * v i := by
      intro v
      conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : D.K) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    set Dl : Derivation k D.K D.K := ∑ i, lam i • ((bF i : D.F) : Derivation k D.K D.K) with hDl
    have hDlA : ∀ a : D.A, Dl ⟨(a : E), hv.A_subset_K a.2⟩ = 0 := by
      intro a
      have h1 : vA a ∈ LinearMap.ker φ := hle (Submodule.subset_span ⟨a, rfl⟩)
      rw [LinearMap.mem_ker, hφv] at h1
      rw [hDl, derivation_finset_sum_apply']
      simpa [Derivation.smul_apply, smul_eq_mul, vA] using h1
    have hDl0 : Dl = 0 := by
      ext x
      obtain ⟨a, ha, b, hb, hb0, hab⟩ := hv.K_eq_fractions (x : E) x.2
      have hbK : b ∈ D.K := hv.A_subset_K hb
      have haK : a ∈ D.K := hv.A_subset_K ha
      have hxb : x * ⟨b, hbK⟩ = ⟨a, haK⟩ := Subtype.ext (by
        show (x : E) * b = a
        rw [hab, div_mul_cancel₀ _ hb0])
      have h1 := congrArg Dl hxb
      rw [Derivation.leibniz, hDlA ⟨a, ha⟩, hDlA ⟨b, hb⟩, smul_zero, zero_add, smul_eq_mul] at h1
      have hb0' : (⟨b, hbK⟩ : D.K) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
      rw [Derivation.zero_apply]
      exact congrArg _ ((mul_eq_zero.1 h1).resolve_left hb0')
    have hlam0 : ∀ i, lam i = 0 := by
      have hli := bF.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      apply hli
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul, Submodule.coe_zero]
      rw [← hDl, hDl0]
    apply hφ0
    apply LinearMap.ext
    intro v
    rw [LinearMap.zero_apply, hφv]
    simp [hlam0]
  obtain ⟨t, ht, hspan, hli⟩ := exists_linearIndependent D.K (Set.range vA)
  haveI : Finite t := hli.finite
  haveI : Fintype t := Fintype.ofFinite t
  have htop' : ⊤ ≤ Submodule.span D.K (Set.range (Subtype.val : t → (Fin ρ → D.K))) := by
    rw [Subtype.range_coe, hspan, htop]
  let bt : Module.Basis t D.K (Fin ρ → D.K) := Module.Basis.mk hli htop'
  have hcard : Fintype.card t = ρ := by
    rw [← Module.finrank_eq_card_basis bt, Module.finrank_fin_fun]
  let e : Fin ρ ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hpt : ∀ j, ∃ a : D.A, vA a = (e j : Fin ρ → D.K) := fun j => ht (e j).2
  choose pt hpt using hpt
  refine ⟨pt, ?_⟩
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  have hcol : (Matrix.of fun i j => ((bF i : D.F) : Derivation k D.K D.K) ⟨(pt j : E), hv.A_subset_K (pt j).2⟩).col =
      fun j => (e j : Fin ρ → D.K) := by
    funext j i
    rw [← hpt j]
    rfl
  rw [hcol]
  exact hli.comp e e.injective

set_option maxHeartbeats 900000 in
theorem exists_degreeZero_frame_extendedFoliation {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    ∃ θs : Fin ρ → Derivation k E E, (∀ i, θs i ∈ extendedFoliation D.K D.F) ∧ (∀ i, ∀ f ∈ D.K, θs i f ∈ D.K) ∧
      (∀ θ ∈ extendedFoliation D.K D.F, ∃ a : Fin ρ → E, θ = ∑ i, a i • θs i) ∧
      ∃ f : Fin ρ → E, (∀ j, f j ∈ D.A) ∧ ∃ Mi : Matrix (Fin ρ) (Fin ρ) E, (∀ i j, Mi i j ∈ D.K) ∧
        ∀ a : Fin ρ → E, ∀ i, ∑ j, (∑ l, a l * θs l (f j)) * Mi j i = a i := by
  classical
  have hv := hP.1.satisfiesConditionsWithoutDensity
  haveI := hv.isAlgebraic
  haveI : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  have hρ : Module.finrank D.K D.F = ρ := hv.finrank_F
  haveI : Module.Free D.K D.F := Module.Free.of_divisionRing D.K D.F
  have hrank : 0 < Module.finrank D.K D.F := hρ.symm ▸ hP.1.ρ1
  haveI : Module.Finite D.K D.F := Module.finite_of_finrank_pos hrank
  let bF : Module.Basis (Fin ρ) D.K D.F := Module.finBasisOfFinrankEq D.K D.F hρ
  have hex : ∀ i, ∃ D' : Derivation k E E, Derivation.compAlgebraMap D.K D' =
      (Algebra.linearMap D.K E).compDer ((bF i : D.F) : Derivation k D.K D.K) :=
    fun i => Algebra.exists_derivation_extend_algebraic _
  choose θs hθs using hex
  have hθa : ∀ i (a : D.K), θs i (a : E) = (((bF i : D.F) : Derivation k D.K D.K) a : E) := fun i a => by
    have := congrArg (fun D' : Derivation k D.K E => D' a) (hθs i)
    simpa [Derivation.compAlgebraMap_apply] using this
  have hFE : ∀ i, θs i ∈ extendedFoliation D.K D.F := fun i =>
    Submodule.subset_span ⟨(bF i : D.F), (bF i).2, hθa i⟩
  have hK : ∀ i, ∀ f ∈ D.K, θs i f ∈ D.K := fun i f hf => by
    rw [show f = ((⟨f, hf⟩ : D.K) : E) from rfl, hθa]; exact SetLike.coe_mem _
  have hspan : ∀ θ ∈ extendedFoliation D.K D.F, ∃ a : Fin ρ → E, θ = ∑ i, a i • θs i := by
    have hle : extendedFoliation D.K D.F ≤ Submodule.span E (Set.range θs) := by
      refine Submodule.span_le.2 ?_
      rintro θ' ⟨D', hD', hθ'⟩
      set c := bF.repr ⟨D', hD'⟩ with hc
      have hsum : (⟨D', hD'⟩ : D.F) = ∑ i, c i • bF i := (bF.sum_repr _).symm
      have h1 : D' = ∑ i, c i • ((bF i : D.F) : Derivation k D.K D.K) := by
        have := congrArg Subtype.val hsum
        rw [Submodule.coe_sum] at this
        simpa only [Submodule.coe_smul] using this
      have heq : θ' = ∑ i, ((c i : D.K) : E) • θs i := by
        apply Algebra.derivation_eq_of_compAlgebraMap_eq (F := D.K)
        ext a
        rw [Derivation.compAlgebraMap_apply, Derivation.compAlgebraMap_apply]
        show θ' (a : E) = (∑ i, ((c i : D.K) : E) • θs i) (a : E)
        rw [hθ' a, derivation_finset_sum_apply', h1, derivation_finset_sum_apply']
        simp only [Derivation.smul_apply, smul_eq_mul, hθa]
        push_cast
        rfl
      rw [heq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro θ hθ
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (hle hθ)
    exact ⟨a, ha.symm⟩
  obtain ⟨pt, hpt⟩ := exists_points_basis_matrix_isUnit P hP bF
  set M : Matrix (Fin ρ) (Fin ρ) D.K := Matrix.of fun i j =>
    ((bF i : D.F) : Derivation k D.K D.K) ⟨(pt j : E), hv.A_subset_K (pt j).2⟩ with hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hpt)
  refine ⟨θs, hFE, hK, hspan, fun j => (pt j : E), fun j => (pt j).2, fun i j => ((M⁻¹ i j : D.K) : E),
    fun i j => (M⁻¹ i j).2, fun a i => ?_⟩
  have hθf : ∀ l j, θs l (pt j : E) = ((M l j : D.K) : E) := fun l j => by
    rw [show ((pt j : D.A) : E) = ((⟨(pt j : E), hv.A_subset_K (pt j).2⟩ : D.K) : E) from rfl, hθa]
    rfl
  simp_rw [hθf]
  have e1 : ∀ l, ∑ j, ((M l j : D.K) : E) * ((M⁻¹ j i : D.K) : E) = if l = i then 1 else 0 := by
    intro l
    have h := congrArg (fun A : Matrix (Fin ρ) (Fin ρ) D.K => A l i) hMM
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    have h2 := congrArg D.K.val h
    rw [map_sum] at h2
    simp only [map_mul] at h2
    split_ifs with hli
    · rw [if_pos hli, map_one] at h2; exact h2
    · rw [if_neg hli, map_zero] at h2; exact h2
  calc ∑ j, (∑ l, a l * ((M l j : D.K) : E)) * ((M⁻¹ j i : D.K) : E)
      = ∑ l, a l * ∑ j, ((M l j : D.K) : E) * ((M⁻¹ j i : D.K) : E) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    _ = a i := by simp_rw [e1]; simp

end Frame

section Graded

set_option synthInstance.maxHeartbeats 200000

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D)

theorem homogeneous_eq_zero_of_sum_eq_zero {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {ι : Type*} (s : Finset ι) (x : ι → Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)
    (y : ι → E) (hy : ∀ i ∈ s, IsHomogeneousForSecondGrading P.chart P.boundaryScale (x i) (y i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, x i - x j ∈ P.gradingLattice → i = j) (hsum : ∑ i ∈ s, y i = 0) :
    ∀ i ∈ s, y i = 0 := by
  classical
  have h1 := hP.2.2.1
  have hzs := zs_ne_zero' P hP
  have hK : ∀ c ∈ P.gradingLattice, laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ D.K := fun c hc => (h1.2.2.2.2.1 c).2 hc
  choose! κ hκ hκy using hy
  have hsumL : ∑ i ∈ s, κ i * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (x i) = 0 := by
    rw [← hsum]; exact Finset.sum_congr rfl fun i hi => (hκy i hi).symm
  intro i0 hi0
  have hc := eq_zero_of_sum_mul_laurentMonomial_eq_zero hzs hK h1.2.2.2.2.2.1 s x κ hκ hsumL (x i0)
  have hc2 : ∑ i ∈ s, (if x i - x i0 ∈ P.gradingLattice then κ i * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (x i) else 0) = 0 := hc
  rw [Finset.sum_eq_single i0] at hc2
  · rw [sub_self, if_pos P.gradingLattice.zero_mem, ← hκy i0 hi0] at hc2; exact hc2
  · intro i hi hne
    rw [if_neg]
    intro hm
    exact hne (hpw i hi i0 hi0 hm)
  · intro h; exact absurd hi0 h

theorem isHomogeneousForSecondGrading_mul {c c' : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ} {x y : E} {n ρ : ℕ} (hP : P.IsAdmissible n ρ)
    (hx : IsHomogeneousForSecondGrading P.chart P.boundaryScale c x) (hy : IsHomogeneousForSecondGrading P.chart P.boundaryScale c' y) : IsHomogeneousForSecondGrading P.chart P.boundaryScale (c + c') (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a * b, D.K.mul_mem ha hb, ?_⟩
  rw [laurentMonomial_add (zs_ne_zero' P hP)]; ring

theorem exists_homogeneous_decomposition_foliationLogDerivations_sliceTangentDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) (θ : Derivation k E E) (hθ : θ ∈ P.foliationLogDerivations) :
    ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (θc : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → Derivation k E E),
      (∀ c ∈ s, θc c ∈ P.foliationLogDerivations ∧ P.IsHomogeneousDerivationForSecondGrading c (θc c) ∧ (θ P.sliceElement = 0 → θc c P.sliceElement = 0)) ∧ θ = ∑ c ∈ s, θc c := by
  classical
  have h1 := hP.2.2.1
  have hzs := zs_ne_zero' P hP
  have hKM : ∀ c ∈ P.gradingLattice, laurentMonomial (scaledBoundary P.chart P.boundaryScale) c ∈ D.K := fun c hc => (h1.2.2.2.2.1 c).2 hc
  obtain ⟨θs, hFE, hKs, hspan, f, hfA, Mi, hMiK, hrec⟩ := exists_degreeZero_frame_extendedFoliation P hP
  obtain ⟨a, ha⟩ := hspan θ hθ.1
  have hθf : ∀ j, θ (f j) = ∑ l, a l * θs l (f j) := fun j => by
    rw [ha, derivation_finset_sum_apply']; simp only [Derivation.smul_apply, smul_eq_mul]
  have haK : ∀ i, a i ∈ scaledBoundaryField P.chart P.boundaryScale := fun i => by
    rw [← hrec a i]
    refine sum_mem fun j _ => mul_mem ?_ (mem_scaledBoundaryField_of_mem_K P.chart P.boundaryScale (hMiK j i))
    rw [← hθf j]
    have hfO : f j ∈ scaledBoundaryNormalization P.chart P.boundaryScale := mem_scaledBoundaryNormalization_of_mem_chartIntersectBase P (mem_chartIntersectBase_of_mem_A P hP (hfA j))
    exact (hθ.2.1 _ hfO).2
  choose sI gI hgK hsumI using fun i => exists_sum_monomials_of_mem_scaledBoundaryField P hP (haK i)

  set S0 := Finset.univ.biUnion sI with hS0
  set s := (S0.image (exponentClass P.gradingLattice)).image (fun y => (Quotient.out y : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) with hs
  have hsM : ∀ c ∈ s, exponentClass P.gradingLattice c ∈ S0.image (exponentClass P.gradingLattice) ∧ c = Quotient.out (exponentClass P.gradingLattice c) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    rw [exponentClass_out]; exact ⟨hy, rfl⟩
  have hpw : ∀ c ∈ s, ∀ c' ∈ s, c - c' ∈ P.gradingLattice → c = c' := by
    intro c hc c' hc' hm
    rw [(hsM c hc).2, (hsM c' hc').2, (exponentClass_eq_iff P.gradingLattice c c').2 hm]
  have hrep : ∀ d ∈ S0, ∃ c ∈ s, d - c ∈ P.gradingLattice ∧ ∀ c' ∈ s, d - c' ∈ P.gradingLattice → c' = c := by
    intro d hd
    refine ⟨Quotient.out (exponentClass P.gradingLattice d), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hd), ?_, ?_⟩
    · have := (exponentClass_eq_iff P.gradingLattice _ _).1 (exponentClass_out P.gradingLattice (exponentClass P.gradingLattice d))
      rw [← neg_sub]; exact neg_mem this
    · intro c' hc' hm
      rw [(hsM c' hc').2]
      congr 1
      exact ((exponentClass_eq_iff P.gradingLattice d c').2 hm).symm

  let B : Fin ρ → (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → E := fun i c =>
    ∑ d ∈ sI i, if d - c ∈ P.gradingLattice then gI i d * laurentMonomial (scaledBoundary P.chart P.boundaryScale) d else 0
  let θc : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → Derivation k E E := fun c => ∑ i, B i c • θs i
  have hθc_apply : ∀ c w, θc c w = ∑ i, B i c * θs i w := fun c w => by
    simp only [θc, derivation_finset_sum_apply', Derivation.smul_apply, smul_eq_mul]
  have hBhom : ∀ i c, IsHomogeneousForSecondGrading P.chart P.boundaryScale c (B i c) := by
    intro i c
    refine isHomogeneousForSecondGrading_sum _ _ fun d hd => ?_
    split_ifs with hm
    · refine ⟨gI i d * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (d - c), D.K.mul_mem (hgK i d hd) (hKM _ hm), ?_⟩
      rw [mul_assoc, ← laurentMonomial_add hzs, sub_add_cancel]
    · exact isHomogeneousForSecondGrading_zero
  have hhom : ∀ c, P.IsHomogeneousDerivationForSecondGrading c (θc c) := by
    intro c e w hw
    rw [hθc_apply]
    refine isHomogeneousForSecondGrading_sum _ _ fun i _ => ?_
    have h0 := isHomogeneousDerivationForSecondGrading_zero_of_preserves_K P hP (θs i) (hKs i) e w hw
    rw [add_zero] at h0
    have := isHomogeneousForSecondGrading_mul P hP (hBhom i c) h0
    rwa [add_comm] at this
  have hsumθ : θ = ∑ c ∈ s, θc c := by
    have hBs : ∀ i, ∑ c ∈ s, B i c = a i := by
      intro i
      rw [hsumI i]
      simp only [B]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdS : d ∈ S0 := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hd⟩
      obtain ⟨c0, hc0, hdc0, huniq⟩ := hrep d hdS
      rw [Finset.sum_eq_single c0]
      · rw [if_pos hdc0]
      · intro c hc hne
        rw [if_neg]
        exact fun hm => hne (huniq c hc hm)
      · intro h; exact absurd hc0 h
    rw [ha]
    simp only [θc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, hBs]
  have hθapp : ∀ w, θ w = ∑ c ∈ s, θc c w := fun w => by
    conv_lhs => rw [hsumθ]
    rw [derivation_finset_sum_apply']
  have hFEc : ∀ c, θc c ∈ extendedFoliation D.K D.F := fun c =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hFE i)

  have hOsh : ∀ c ∈ s, ∀ o ∈ scaledBoundaryNormalization P.chart P.boundaryScale, θc c o ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
    intro c hc o ho
    obtain ⟨t, hh, hht, hos⟩ := h1.2.2.2.2.2.2.1 o ho
    rw [hos, map_sum]
    refine sum_mem fun e he => ?_
    have hhe : IsHomogeneousForSecondGrading P.chart P.boundaryScale e (hh e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e) := ⟨hh e, (hht e he).1, rfl⟩
    refine mem_scaledBoundaryNormalization_of_sum_homogeneous P hP s (fun c' => e + c') (fun c' => θc c' (hh e * laurentMonomial (scaledBoundary P.chart P.boundaryScale) e))
      (fun c' _ => hhom c' e _ hhe) ?_ ?_ c hc
    · intro c' hc' c'' hc'' hm
      apply hpw c' hc' c'' hc''
      simpa using hm
    · rw [← hθapp]; exact hθ.2.1 _ (hht e he).2
  have hbdy : ∀ c ∈ s, ∀ b, ∃ w ∈ scaledBoundaryNormalization P.chart P.boundaryScale, θc c (scaledBoundary P.chart P.boundaryScale b) = scaledBoundary P.chart P.boundaryScale b * w := by
    intro c hc b
    obtain ⟨w, hw, hwe⟩ := hθ.2.2 b
    have hzb : IsHomogeneousForSecondGrading P.chart P.boundaryScale (Pi.single b 1) (scaledBoundary P.chart P.boundaryScale b) := ⟨1, D.K.one_mem, by rw [laurentMonomial_single_one, one_mul]⟩
    have hcomp := mem_scaledBoundaryNormalization_of_sum_homogeneous P hP s (fun c' => c') (fun c' => θc c' (scaledBoundary P.chart P.boundaryScale b) / scaledBoundary P.chart P.boundaryScale b)
      (fun c' _ => by
        obtain ⟨κ, hκ, hk⟩ := hhom c' _ _ hzb
        refine ⟨κ, hκ, ?_⟩
        rw [hk, laurentMonomial_add hzs, laurentMonomial_single_one]
        field_simp [hzs b])
      (fun c' hc' c'' hc'' hm => hpw c' hc' c'' hc'' hm)
      (by rw [← Finset.sum_div, ← hθapp, hwe]; field_simp [hzs b]; exact hw) c hc
    exact ⟨_, hcomp, by field_simp [hzs b]⟩
  have hut : θ P.sliceElement = 0 → ∀ c ∈ s, θc c P.sliceElement = 0 := by
    intro h0
    have hut1 : IsHomogeneousForSecondGrading P.chart P.boundaryScale P.sliceExponent P.sliceElement := ⟨P.sliceCoefficient, hP.2.2.2.2.2.1, rfl⟩
    exact homogeneous_eq_zero_of_sum_eq_zero P hP s (fun c' => P.sliceExponent + c') (fun c' => θc c' P.sliceElement) (fun c' _ => hhom c' _ _ hut1)
      (fun c' hc' c'' hc'' hm => hpw c' hc' c'' hc'' (by simpa using hm)) (by rw [← hθapp]; exact h0)
  exact ⟨s, θc, fun c hc => ⟨⟨hFEc c, hOsh c hc, hbdy c hc⟩, hhom c, fun h0 => hut h0 c hc⟩, hsumθ⟩

theorem exists_homogeneous_decomposition_foliationLogDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    ∀ θ ∈ P.foliationLogDerivations, ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (θc : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → Derivation k E E),
      (∀ c ∈ s, θc c ∈ P.foliationLogDerivations ∧ P.IsHomogeneousDerivationForSecondGrading c (θc c)) ∧ θ = ∑ c ∈ s, θc c := by
  intro θ hθ
  obtain ⟨s, θc, h, he⟩ := exists_homogeneous_decomposition_foliationLogDerivations_sliceTangentDerivations P hP θ hθ
  exact ⟨s, θc, fun c hc => ⟨(h c hc).1, (h c hc).2.1⟩, he⟩

theorem exists_homogeneous_decomposition_sliceTangentDerivations {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    ∀ θ ∈ P.sliceTangentDerivations, ∃ (s : Finset (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ)) (θc : (Fin P.chart.r ⊕ Fin D.numBoundary → ℤ) → Derivation k E E),
      (∀ c ∈ s, θc c ∈ P.sliceTangentDerivations ∧ P.IsHomogeneousDerivationForSecondGrading c (θc c)) ∧ θ = ∑ c ∈ s, θc c := by
  intro θ hθ
  obtain ⟨s, θc, h, he⟩ := exists_homogeneous_decomposition_foliationLogDerivations_sliceTangentDerivations P hP θ hθ.1
  exact ⟨s, θc, fun c hc => ⟨⟨(h c hc).1, (h c hc).2.2 hθ.2⟩, (h c hc).2.1⟩, he⟩

end Graded

end Foliation.AllRanks.Local.Slicing
