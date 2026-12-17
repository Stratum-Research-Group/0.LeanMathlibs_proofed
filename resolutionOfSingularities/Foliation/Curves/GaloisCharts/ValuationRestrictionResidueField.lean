import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.GaloisCharts.ValuationDivisionByRamification

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels IsLocalRing

universe u

section Gen

theorem exists_valueGroup_eq_multiples {K : Type u} [Field K] (ν : AddValuation K (WithTop ℤ)) (x₁ : K) (hx₁ : x₁ ≠ 0)
    (hν₁ : ν x₁ ≠ 0) : ∃ e : ℕ, 0 < e ∧ (∃ x : K, ν x = (((e : ℕ) : ℤ) : WithTop ℤ)) ∧
      ∀ x : K, x ≠ 0 → ∃ z : ℤ, ν x = (((e : ℤ) * z : ℤ) : WithTop ℤ) := by
  let H : AddSubgroup ℤ :=
    { carrier := {z | ∃ x : K, x ≠ 0 ∧ ν x = (z : WithTop ℤ)}
      add_mem' := by
        rintro _ _ ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
        exact ⟨x * y, mul_ne_zero hx hy, by rw [AddValuation.map_mul, hxz, hyz, WithTop.coe_add]⟩
      zero_mem' := ⟨1, one_ne_zero, by rw [AddValuation.map_one]; rfl⟩
      neg_mem' := by
        rintro z ⟨x, hx, hxz⟩
        exact ⟨x⁻¹, inv_ne_zero hx, by rw [AddValuation.map_inv, hxz]; rfl⟩ }
  have hval : ∀ x : K, x ≠ 0 → ∃ z : ℤ, z ∈ H ∧ ν x = (z : WithTop ℤ) := by
    intro x hx
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hx)
    exact ⟨z, ⟨x, hx, hz.symm⟩, hz.symm⟩
  obtain ⟨aH, ha⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp H.isAddCyclic
  let a : ℤ := aH
  have hmem : ∀ z, z ∈ H ↔ ∃ n : ℤ, n • a = z := by
    intro z
    constructor
    · intro hz
      have h : (⟨z, hz⟩ : H) ∈ AddSubgroup.zmultiples aH := by rw [ha]; exact AddSubgroup.mem_top _
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      exact ⟨n, congrArg Subtype.val hn⟩
    · rintro ⟨n, rfl⟩
      exact H.zsmul_mem aH.2 n
  obtain ⟨z₁, hz₁H, hz₁⟩ := hval x₁ hx₁
  have hz₁0 : z₁ ≠ 0 := by rintro rfl; exact hν₁ hz₁
  have ha0 : a ≠ 0 := by
    intro ha0
    obtain ⟨n, hn⟩ := (hmem z₁).1 hz₁H
    rw [ha0, smul_zero] at hn; exact hz₁0 hn.symm
  refine ⟨a.natAbs, Int.natAbs_pos.2 ha0, ?_, ?_⟩
  · obtain ⟨x, hx, hxa⟩ := ((hmem a).2 ⟨1, one_smul _ _⟩)
    rcases le_or_gt 0 a with h | h
    · exact ⟨x, by rw [hxa, Int.natAbs_of_nonneg h]⟩
    · refine ⟨x⁻¹, ?_⟩
      rw [AddValuation.map_inv, hxa, Int.ofNat_natAbs_of_nonpos h.le]; rfl
  · intro x hx
    obtain ⟨z, hzH, hz⟩ := hval x hx
    obtain ⟨n, rfl⟩ := (hmem z).1 hzH
    have hdvd : ((a.natAbs : ℕ) : ℤ) ∣ n • a := by
      rw [smul_eq_mul]; exact dvd_mul_of_dvd_right (Int.natAbs_dvd.2 dvd_rfl) n
    obtain ⟨w, hw⟩ := hdvd
    exact ⟨w, by rw [hz, hw]⟩

end Gen

section Residue

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem isUnit_iff_addValuation_eq_zero {F : Type u} [Field F] [Algebra k F] (v : AddValuation F (WithTop ℤ)) (S : Subalgebra k F)
    (hS : ∀ x, x ∈ S ↔ 0 ≤ v x) (a : S) : IsUnit a ↔ v (a : F) = 0 := by
  rw [isUnit_iff_coe_inv_mem]
  have ha := (hS a).1 a.2
  constructor
  · rintro ⟨h0, hinv⟩
    have h2 := (hS _).1 hinv
    rw [AddValuation.map_inv] at h2
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff v).2 h0)
    rw [← hz] at ha h2 ⊢
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h2
    have h3 : (0 : ℤ) ≤ z := by exact_mod_cast ha
    have h4 : (0 : ℤ) ≤ -z := by exact_mod_cast h2
    have : z = 0 := by omega
    rw [this]; rfl
  · intro h
    have h0 : (a : F) ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at h; exact WithTop.top_ne_coe h
    refine ⟨h0, (hS _).2 ?_⟩
    rw [AddValuation.map_inv, h]; simp

theorem exists_residue_lift_trdeg [FiniteDimensional K L] (μ : AddValuation L (WithTop ℤ)) (O₁ : Subalgebra k L)
    [IsLocalRing O₁] (hO1 : ∀ x, x ∈ O₁ ↔ 0 ≤ μ x) (d : ℕ)
    (hd : Algebra.trdeg k (ResidueField O₁) = d) :
    ∃ y : Fin d → K, ∀ P : MvPolynomial (Fin d) k, P ≠ 0 →
      μ (algebraMap K L (MvPolynomial.aeval y P)) = 0 := by
  let ν := μ.comap (algebraMap K L)
  have hνapp : ∀ x : K, ν x = μ (algebraMap K L x) := fun x => rfl
  let O₀ : Subalgebra k K := O₁.comap (IsScalarTower.toAlgHom k K L)
  have hO0 : ∀ x : K, x ∈ O₀ ↔ 0 ≤ ν x := fun x => hO1 (algebraMap K L x)
  have hunit0 : ∀ a : O₀, IsUnit a ↔ ν (a : K) = 0 := isUnit_iff_addValuation_eq_zero ν O₀ hO0
  have hunit1 : ∀ a : O₁, IsUnit a ↔ μ (a : L) = 0 := isUnit_iff_addValuation_eq_zero μ O₁ hO1
  haveI : IsLocalRing O₀ := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    rw [hunit0, hunit0]
    have ha := (hO0 a).1 a.2
    rcases eq_or_lt_of_le ha with h | h
    · exact Or.inl h.symm
    · right
      have : ((1 - a : O₀) : K) = 1 - (a : K) := by push_cast; rfl
      rw [this, AddValuation.map_sub_eq_of_lt_left ν (by rw [AddValuation.map_one]; exact h),
        AddValuation.map_one]
  let incl : O₀ →+* O₁ :=
    { toFun := fun x => ⟨algebraMap K L x, x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hincl : ∀ x : O₀, ((incl x : O₁) : L) = algebraMap K L x := fun x => rfl
  letI : Algebra O₀ O₁ := incl.toAlgebra
  haveI : IsLocalHom (algebraMap O₀ O₁) := ⟨fun a ha => by
    rw [hunit1] at ha; rw [hunit0]; exact ha⟩
  haveI : IsScalarTower k O₀ O₁ := IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext (by
    show algebraMap k L c = algebraMap K L (algebraMap k K c)
    exact IsScalarTower.algebraMap_apply k K L c))

  haveI halg : Algebra.IsAlgebraic (ResidueField O₀) (ResidueField O₁) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    have hxalg : IsIntegral K (x : L) := Algebra.IsIntegral.isIntegral _
    set p := minpoly K (x : L) with hp
    have hp0 : p ≠ 0 := minpoly.ne_zero hxalg
    obtain ⟨j, hj, hjmin⟩ := p.support.exists_min_image (fun i => ν (p.coeff i))
      (Polynomial.nonempty_support_iff.2 hp0)
    have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    set c := p.coeff j with hc
    set q := Polynomial.C c⁻¹ * p with hq
    have hqc : ∀ i, q.coeff i ∈ O₀ := by
      intro i
      rw [hq, Polynomial.coeff_C_mul, hO0]
      by_cases hi : p.coeff i = 0
      · rw [hi, mul_zero, AddValuation.map_zero]; exact le_top
      · rw [AddValuation.map_mul, AddValuation.map_inv]
        have h1 := hjmin i (Polynomial.mem_support_iff.2 hi)
        obtain ⟨zc, hzc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hcj)
        obtain ⟨zi, hzi⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 hi)
        rw [← hzc, ← hzi] at h1
        rw [← hzc, ← hzi, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
        have : zc ≤ zi := by exact_mod_cast h1
        exact_mod_cast (by omega : (0 : ℤ) ≤ -zc + zi)
    have hlift : q ∈ Polynomial.lifts (O₀.val : O₀ →+* K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i; exact ⟨⟨_, hqc i⟩, rfl⟩
    obtain ⟨Q, hQ⟩ := hlift
    rw [Polynomial.coe_mapRingHom] at hQ
    have hQj : Q.coeff j = 1 := by
      apply Subtype.ext
      have := congrArg (fun r => Polynomial.coeff r j) hQ
      simp only [Polynomial.coeff_map] at this
      rw [show ((Q.coeff j : O₀) : K) = (O₀.val : O₀ →+* K) (Q.coeff j) from rfl, this, hq,
        Polynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ hcj]
      rfl
    refine ⟨Q.map (residue O₀), ?_, ?_⟩
    · intro h0
      have := congrArg (fun r => Polynomial.coeff r j) h0
      simp only [Polynomial.coeff_map, hQj, map_one, Polynomial.coeff_zero] at this
      exact one_ne_zero this
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (ResidueField O₀) (ResidueField O₁)).comp (residue O₀) =
          (residue O₁).comp (algebraMap O₀ O₁) := by
        ext a; rfl
      rw [hcomp, ← Polynomial.hom_eval₂]
      have hev : Q.eval₂ (algebraMap O₀ O₁) x = 0 := by
        apply Subtype.ext
        have e1 := Polynomial.hom_eval₂ Q (algebraMap O₀ O₁) (O₁.val : O₁ →+* L) x
        have e2 : (O₁.val : O₁ →+* L).comp (algebraMap O₀ O₁) = (algebraMap K L).comp (O₀.val : O₀ →+* K) := by
          ext a; rfl
        rw [e2, ← Polynomial.eval₂_map, hQ, hq, Polynomial.eval₂_mul, Polynomial.eval₂_C] at e1
        show (O₁.val : O₁ →+* L) (Q.eval₂ (algebraMap O₀ O₁) x) = 0
        rw [e1]
        have : p.eval₂ (algebraMap K L) (x : L) = 0 := by
          rw [← Polynomial.aeval_def, hp]; exact minpoly.aeval K (x : L)
        rw [show (O₁.val : O₁ →+* L) x = (x : L) from rfl, this, mul_zero]
      rw [hev, map_zero]

  haveI : FaithfulSMul k (ResidueField O₀) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  haveI : FaithfulSMul (ResidueField O₀) (ResidueField O₁) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hadd := trdeg_add_eq k (ResidueField O₀) (A := ResidueField O₁)
  rw [trdeg_eq_zero_iff.2 halg, add_zero, hd] at hadd
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (ResidueField O₀)
  have hcard : Cardinal.mk s = d := by rw [hs.cardinalMk_eq_trdeg, hadd]
  obtain ⟨es⟩ := Cardinal.mk_eq_nat_iff.1 hcard
  have hind : AlgebraicIndependent k (fun i : Fin d => (es.symm i : ResidueField O₀)) :=
    hs.1.comp _ es.symm.injective
  choose y0 hy0 using fun i : Fin d => IsLocalRing.residue_surjective (R := O₀) (es.symm i : ResidueField O₀)
  refine ⟨fun i => (y0 i : K), fun P hP => ?_⟩
  have e1 : MvPolynomial.aeval (fun i => (y0 i : K)) P = ((MvPolynomial.aeval y0 P : O₀) : K) := by
    rw [show ((MvPolynomial.aeval y0 P : O₀) : K) = O₀.val (MvPolynomial.aeval y0 P) from rfl,
      MvPolynomial.comp_aeval_apply]
    rfl
  have e2 : residue O₀ (MvPolynomial.aeval y0 P) = MvPolynomial.aeval (fun i => (es.symm i : ResidueField O₀)) P := by
    have := MvPolynomial.comp_aeval_apply (R := k) y0 (IsScalarTower.toAlgHom k O₀ (ResidueField O₀)) P
    rw [IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq] at this
    rw [this]; simp only [hy0]
  have hne : residue O₀ (MvPolynomial.aeval y0 P) ≠ 0 := by
    rw [e2]; exact fun h => hP ((map_eq_zero_iff _ hind).1 h)
  have hu := (residue_ne_zero_iff_isUnit _).1 hne
  rw [hunit0] at hu
  rw [e1]; exact hu

end Residue

end Foliation.Curves.GaloisCharts
