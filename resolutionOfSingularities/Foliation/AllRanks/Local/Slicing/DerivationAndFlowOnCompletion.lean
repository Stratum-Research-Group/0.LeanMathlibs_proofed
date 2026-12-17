import Foliation.AllRanks.Local.Slicing.SliceEquationLemmas
import Foliation.AllRanks.Local.Slicing.DerivationExtendCompletion

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Alg

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem fallingFactorialApply_succ (W : Derivation k E E) (j : ℕ) (f : E) :
    fallingFactorialApply W (j + 1) f = W (fallingFactorialApply W j f) - (j : E) * fallingFactorialApply W j f := rfl

theorem fallingFactorialApply_mem (S : Subalgebra k E) (W : Derivation k E E) (hW : ∀ s ∈ S, W s ∈ S) :
    ∀ (j : ℕ) (f : E), f ∈ S → fallingFactorialApply W j f ∈ S := by
  intro j f hf
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [fallingFactorialApply_succ]
    exact S.sub_mem (hW _ ih) (S.mul_mem (natCast_mem S j) ih)

theorem inv_natFactorial_eq_algebraMap (j : ℕ) : ((Nat.factorial j : E))⁻¹ = algebraMap k E ((Nat.factorial j : k)⁻¹) := by
  rw [map_inv₀, map_natCast]

theorem alternating_fallingFactorialApply_sum_mem (S : Subalgebra k E) (W : Derivation k E E) (hW : ∀ s ∈ S, W s ∈ S) (N : ℕ) (f : E)
    (hf : f ∈ S) : ∑ j ∈ Finset.range (N + 1), (-1 : E) ^ j * fallingFactorialApply W j f / (Nat.factorial j : E) ∈ S := by
  refine S.sum_mem fun j _ => ?_
  rw [div_eq_mul_inv, inv_natFactorial_eq_algebraMap (k := k)]
  exact S.mul_mem (S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) j) (fallingFactorialApply_mem S W hW j f hf)) (S.algebraMap_mem _)

theorem pow_mul_iterate_eq_fallingFactorialApply_smul (V : Derivation k E E) (ut : E) (hVu : V ut = 1) :
    ∀ (j : ℕ) (f : E), ut ^ j * (⇑V)^[j] f = fallingFactorialApply (ut • V) j f := by
  intro j f
  induction j with
  | zero => simp [fallingFactorialApply]
  | succ j ih =>
    rw [fallingFactorialApply_succ, ← ih, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow, hVu,
      Function.iterate_succ_apply']
    simp only [smul_eq_mul, nsmul_eq_mul, _root_.mul_one]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

end Alg

section Hom1

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {C : RationalChart D} {ep : Fin C.r ⊕ Fin D.numBoundary → E} {c : Fin C.r ⊕ Fin D.numBoundary → ℤ}

theorem isHomogeneousForSecondGrading_zero : IsHomogeneousForSecondGrading C ep c 0 := ⟨0, D.K.zero_mem, by rw [MulZeroClass.zero_mul]⟩

theorem isHomogeneousForSecondGrading_add {z w : E} (hz : IsHomogeneousForSecondGrading C ep c z) (hw : IsHomogeneousForSecondGrading C ep c w) : IsHomogeneousForSecondGrading C ep c (z + w) := by
  obtain ⟨a, ha, rfl⟩ := hz; obtain ⟨b, hb, rfl⟩ := hw
  exact ⟨a + b, D.K.add_mem ha hb, by ring⟩

theorem isHomogeneousForSecondGrading_mul_of_mem_field {a z : E} (ha : a ∈ D.K) (hz : IsHomogeneousForSecondGrading C ep c z) : IsHomogeneousForSecondGrading C ep c (a * z) := by
  obtain ⟨b, hb, rfl⟩ := hz
  exact ⟨a * b, D.K.mul_mem ha hb, by ring⟩

theorem isHomogeneousForSecondGrading_sub {z w : E} (hz : IsHomogeneousForSecondGrading C ep c z) (hw : IsHomogeneousForSecondGrading C ep c w) : IsHomogeneousForSecondGrading C ep c (z - w) := by
  obtain ⟨a, ha, rfl⟩ := hz; obtain ⟨b, hb, rfl⟩ := hw
  exact ⟨a - b, D.K.sub_mem ha hb, by ring⟩

theorem isHomogeneousForSecondGrading_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, IsHomogeneousForSecondGrading C ep c (f i)) :
    IsHomogeneousForSecondGrading C ep c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isHomogeneousForSecondGrading_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isHomogeneousForSecondGrading_add (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Hom1

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem derivationAndFlowOnCompletion_holds : SliceFieldTruncatedFlow k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hS hP M1 N1 ep h1 h1R hComp k1 c1 hSl ut V VVd X₀
  have hutdef : ut = k1 * laurentMonomial (scaledBoundary C ep) c1 := rfl
  have hVdef : V = (X ut)⁻¹ • X := rfl
  have hVVddef : VVd = ut • V := rfl
  have hX0def : X₀ = laurentMonomial D.n (-al) • X := rfl
  clear_value ut V VVd X₀
  have hchar : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hD := hS.satisfiesConditionsWithoutDensity
  have hn : ∀ i, D.n i ≠ 0 := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hD
  have hC : C.IsChart := hS.isOfRationalType.1
  have hA : C.MonomialCondition := hS.isOfRationalType.2.1
  have hH : IsHenselizationAtOrigin C.κ C.R C.vars := hC.isHenselizationAtOrigin
  obtain ⟨hk, hHL, hy, hspan, -⟩ := id hH
  have hep : ∀ b, ep b ≠ 0 := fun b => (isUnitIn_ep C hA h1 h1R.1 b).2.1
  have hz : ∀ b, scaledBoundary C ep b ≠ 0 := zs_ne_zero C hA hn hep
  obtain ⟨hk1K, hk1ne, ⟨w0, hw0, hut⟩, hutO, -⟩ := hSl
  have hutE : ut = w0 * ((C.u p0 : C.R) : E) := by rw [hutdef]; exact hut
  have hutR : ut ∈ C.R := by rw [hutE]; exact C.R.mul_mem hw0.1 (C.u p0).2
  have hune : ut ≠ 0 := by rw [hutE]; exact mul_ne_zero hw0.2.1 (u_ne_zero C hH p0)
  have huMax : C.u p0 ∈ maximalIdeal C.R := hy (.inr (.inr p0))

  set xg := C.laurentMonomial (-cg) with hxg
  have hXR : ∀ s ∈ C.R, xg * X s ∈ C.R := fun s hs => by
    have := hS.scaled_isLogDerivation.1 s hs
    rwa [Derivation.smul_apply, smul_eq_mul] at this
  have hXU0 : IsUnitIn C.R (xg * X (C.u p0)) := hS.scaled_apply_isUnit
  have hw0R : (w0 : E) ∈ C.R := hw0.1
  set a0 := w0 * (xg * X (C.u p0)) with ha0
  have ha0ne : a0 ≠ 0 := mul_ne_zero hw0.2.1 hXU0.2.1
  have hXut : xg * X ut = a0 * (1 + ((C.u p0 : E) * (xg * X w0)) * a0⁻¹) := by
    rw [_root_.mul_add, _root_.mul_one, mul_left_comm a0, mul_inv_cancel₀ ha0ne, _root_.mul_one, hutE, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ha0]; ring
  have hXU : IsUnitIn C.R (xg * X ut) := by
    rw [hXut]
    have hzR : ((C.u p0 : E) * (xg * X w0)) * a0⁻¹ ∈ C.R :=
      C.R.mul_mem (C.R.mul_mem (C.u p0).2 (hXR w0 hw0R)) (isUnitIn_inv (isUnitIn_mul hw0 hXU0)).1
    refine isUnitIn_mul (isUnitIn_mul hw0 hXU0) (isUnitIn_one_add hzR ?_)
    have e : (⟨_, hzR⟩ : C.R) = C.u p0 * ⟨(xg * X w0) * a0⁻¹,
        C.R.mul_mem (hXR w0 hw0R) (isUnitIn_inv (isUnitIn_mul hw0 hXU0)).1⟩ := Subtype.ext (by simp; ring)
    have hm : (⟨_, hzR⟩ : C.R) ∈ maximalIdeal C.R := by rw [e]; exact Ideal.mul_mem_right _ _ huMax
    exact (mem_maximalIdeal _).1 hm
  have hxg0 : xg ≠ 0 := left_ne_zero_of_mul hXU.2.1
  have hXne : X ut ≠ 0 := right_ne_zero_of_mul hXU.2.1
  have hVapp : ∀ s, V s = (X ut)⁻¹ * X s := fun s => by rw [hVdef]; rfl
  have hVu : V ut = 1 := by rw [hVapp]; exact inv_mul_cancel₀ hXne
  have hVx : ∀ s, V s = (xg * X ut)⁻¹ * (xg * X s) := fun s => by
    rw [hVapp]; field_simp
  have hVR : ∀ s ∈ C.R, V s ∈ C.R := fun s hs => by
    rw [hVx]; exact C.R.mul_mem hXU.2.2 (hXR s hs)
  have hVlam : IsLogDerivation C.R (chartBoundary C) V := by
    refine ⟨hVR, fun i => ?_⟩
    obtain ⟨w, hw, hw'⟩ := hS.scaled_isLogDerivation.2 i
    rw [Derivation.smul_apply, smul_eq_mul] at hw'
    exact ⟨(xg * X ut)⁻¹ * w, C.R.mul_mem hXU.2.2 hw, by rw [hVx, hw']; ring⟩
  have hVFE : V ∈ extendedFoliation D.K D.F := by rw [hVdef]; exact Submodule.smul_mem _ _ hS.isFoliationLogDerivation.1

  have hnα : laurentMonomial D.n al ≠ 0 := laurentMonomial_ne_zero hn al
  have hX0app : ∀ s, X₀ s = (laurentMonomial D.n al)⁻¹ * X s := fun s => by
    rw [hX0def, Derivation.smul_apply, smul_eq_mul, laurentMonomial_neg]
  have hX0K : ∀ f ∈ D.K, X₀ f ∈ D.K := by
    intro f hf
    obtain ⟨k₀, hk₀, hk⟩ := hS.isHomogeneous 0 f ⟨f, hf, by simp [laurentMonomial_zero']⟩
    rw [hX0app, hk, zero_add]
    have : (laurentMonomial D.n al)⁻¹ * (k₀ * laurentMonomial D.n al) = k₀ := by field_simp
    rw [this]; exact hk₀
  have hlog : ∀ c, X₀ (laurentMonomial (scaledBoundary C ep) c) / laurentMonomial (scaledBoundary C ep) c ∈ D.K := by
    intro c
    have hg : laurentMonomial (scaledBoundary C ep) c ≠ 0 := laurentMonomial_ne_zero hz c
    obtain ⟨m, hm⟩ : ∃ m, N1 = m + 1 := ⟨N1 - 1, by have := h1.1; omega⟩
    have hgN : laurentMonomial (scaledBoundary C ep) c ^ N1 ∈ D.K := by
      have hM : ((N1 : ℤ) • c) ∈ M1 := by rw [natCast_zsmul]; exact h1.2.1 c
      have := (h1.2.2.2.2.1 ((N1 : ℤ) • c)).2 hM
      rwa [laurentMonomial_zsmul, zpow_natCast] at this
    have e : X₀ (laurentMonomial (scaledBoundary C ep) c) / laurentMonomial (scaledBoundary C ep) c =
        X₀ (laurentMonomial (scaledBoundary C ep) c ^ N1) / laurentMonomial (scaledBoundary C ep) c ^ N1 / (N1 : E) := by
      rw [Derivation.leibniz_pow, hm]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      have : ((m + 1 : ℕ) : E) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp
      ring
    rw [e]
    exact D.K.div_mem (D.K.div_mem (hX0K _ hgN) hgN) (natCast_mem D.K N1)
  have hX0ut : X₀ ut / ut ∈ D.K := by
    have hg : laurentMonomial (scaledBoundary C ep) c1 ≠ 0 := laurentMonomial_ne_zero hz c1
    have e : X₀ ut / ut = X₀ k1 / k1 + X₀ (laurentMonomial (scaledBoundary C ep) c1) / laurentMonomial (scaledBoundary C ep) c1 := by
      rw [hutdef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [e]; exact D.K.add_mem (D.K.div_mem (hX0K k1 hk1K) hk1K) (hlog c1)
  have hX0ne : X₀ ut ≠ 0 := by rw [hX0app]; exact mul_ne_zero (inv_ne_zero hnα) hXne
  have hVVd : VVd = (ut / X₀ ut) • X₀ := by
    ext s
    rw [hVVddef, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, hVapp, hX0app, hX0app]
    field_simp
  have hqK : ut / X₀ ut ∈ D.K := by rw [← inv_div]; exact D.K.inv_mem hX0ut
  have hVVdapp : ∀ s, VVd s = ut * V s := fun s => by rw [hVVddef]; rfl
  have hVVdK : ∀ f ∈ D.K, VVd f ∈ D.K := fun f hf => by
    rw [hVVd, Derivation.smul_apply, smul_eq_mul]; exact D.K.mul_mem hqK (hX0K f hf)
  have hom1 : ∀ c z, IsHomogeneousForSecondGrading C ep c z → IsHomogeneousForSecondGrading C ep c (VVd z) := by
    rintro c _ ⟨k₀, hk₀, rfl⟩
    have hg : laurentMonomial (scaledBoundary C ep) c ≠ 0 := laurentMonomial_ne_zero hz c
    refine ⟨ut / X₀ ut * (k₀ * (X₀ (laurentMonomial (scaledBoundary C ep) c) / laurentMonomial (scaledBoundary C ep) c) + X₀ k₀),
      D.K.mul_mem hqK (D.K.add_mem (D.K.mul_mem hk₀ (hlog c)) (hX0K k₀ hk₀)), ?_⟩
    rw [hVVd, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    generalize ut / X₀ ut = q
    generalize X₀ (laurentMonomial (scaledBoundary C ep) c) = a
    field_simp
  have hom1V : ∀ c z, IsHomogeneousForSecondGrading C ep c z → IsHomogeneousForSecondGrading C ep (c - c1) (V z) := by
    intro c z hzc
    obtain ⟨k', hk', e⟩ := hom1 c z hzc
    have hg1 : laurentMonomial (scaledBoundary C ep) c1 ≠ 0 := laurentMonomial_ne_zero hz c1
    refine ⟨k1⁻¹ * k', D.K.mul_mem (D.K.inv_mem hk1K) hk', ?_⟩
    have eV : V z = ut⁻¹ * VVd z := by rw [hVVdapp, inv_mul_cancel_left₀ hune]
    rw [eV, e, laurentMonomial_sub hz]
    rw [hutdef]
    field_simp
  have hKsh : ∀ x ∈ D.K, x ∈ scaledBoundaryField C ep := fun x hx => by
    rw [scaledBoundaryField, IntermediateField.mem_restrictScalars]
    exact (IntermediateField.adjoin D.K _).algebraMap_mem ⟨x, hx⟩
  have hgK : ∀ c, laurentMonomial (scaledBoundary C ep) c ∈ scaledBoundaryField C ep := fun c => by
    refine prod_mem fun b _ => zpow_mem ?_ _
    rw [scaledBoundaryField, IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin D.K _ ⟨b, rfl⟩
  have hVO : ∀ o ∈ scaledBoundaryNormalization C ep, V o ∈ scaledBoundaryNormalization C ep := by
    intro o ho
    have ho' := (h1R.2.2.2.1 o).2 ho
    obtain ⟨s, f, hf, rfl⟩ := h1.2.2.2.2.2.2.1 _ ho
    refine (h1R.2.2.2.1 _).1 ⟨hVR _ ho'.1, ?_⟩
    rw [map_sum]
    refine sum_mem fun c hc => ?_
    obtain ⟨k', hk', e⟩ := hom1V c _ ⟨f c, (hf c hc).1, rfl⟩
    rw [e]; exact mul_mem (hKsh _ hk') (hgK _)

  have hfall : ∀ (j : ℕ) (f : E), ut ^ j * (⇑V)^[j] f = fallingFactorialApply VVd j f := by rw [hVVddef]; exact pow_mul_iterate_eq_fallingFactorialApply_smul V ut hVu
  have hphi : ∀ (N : ℕ) (f : E), truncatedFlow V ut N f =
      ∑ j ∈ Finset.range (N + 1), (-1 : E) ^ j * fallingFactorialApply VVd j f / (Nat.factorial j : E) := by
    intro N f
    unfold truncatedFlow
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, _root_.mul_assoc, hfall]
  have hVVdR : ∀ s ∈ C.R, VVd s ∈ C.R := fun s hs => by rw [hVVdapp]; exact C.R.mul_mem hutR (hVR s hs)
  have hVVdO1 : ∀ s ∈ chartIntersectBase C, VVd s ∈ chartIntersectBase C := fun s hs => by
    obtain ⟨hs1, hs2⟩ := hs
    exact ⟨hVVdR s hs1, hVVdK s hs2⟩
  have hutO' : ut ∈ scaledBoundaryNormalization C ep := by rw [hutdef]; exact hutO
  have hVVdO : ∀ s ∈ scaledBoundaryNormalization C ep, VVd s ∈ scaledBoundaryNormalization C ep := fun s hs => by
    rw [hVVdapp]; exact (scaledBoundaryNormalization C ep).mul_mem hutO' (hVO s hs)
  have hfallDeg : ∀ c z, IsHomogeneousForSecondGrading C ep c z → ∀ j, IsHomogeneousForSecondGrading C ep c (fallingFactorialApply VVd j z) := by
    intro c z hzc j
    induction j with
    | zero => exact hzc
    | succ j ih =>
      rw [fallingFactorialApply_succ]
      exact isHomogeneousForSecondGrading_sub (hom1 c _ ih) (isHomogeneousForSecondGrading_mul_of_mem_field (natCast_mem D.K j) ih)

  refine ⟨⟨hXU, hVFE, hVlam, hVu⟩, ⟨hX0ut, hX0ne, hVVd, hVVdK, hom1, hom1V, hVO⟩,
    ⟨hfall, hphi, fun N f hf => by rw [hphi]; exact alternating_fallingFactorialApply_sum_mem D.K.toSubalgebra VVd hVVdK N f hf,
      fun N f hf => by rw [hphi]; exact alternating_fallingFactorialApply_sum_mem (chartIntersectBase C) VVd hVVdO1 N f hf,
      fun N f hf => by rw [hphi]; exact alternating_fallingFactorialApply_sum_mem (scaledBoundaryNormalization C ep) VVd hVVdO N f hf,
      fun N c z hzc => by
        rw [hphi]
        refine isHomogeneousForSecondGrading_sum _ _ fun j _ => ?_
        have e : (-1 : E) ^ j * fallingFactorialApply VVd j z / (Nat.factorial j : E) =
            ((-1 : E) ^ j / (Nat.factorial j : E)) * fallingFactorialApply VVd j z := by ring
        rw [e]
        exact isHomogeneousForSecondGrading_mul_of_mem_field (D.K.div_mem (pow_mem (neg_mem (one_mem D.K)) j) (natCast_mem D.K _))
          (hfallDeg c z hzc j)⟩, ?_⟩
  intro cmp hcmp
  refine ⟨⟨chartCompletionDerivation C hk hH hcmp hVR, isCompletionDerivationExtension_chartCompletionDerivation hk hH hcmp hVR,
    fun W hW => isCompletionDerivationExtension_unique hk hcmp hVR W _ hW (isCompletionDerivationExtension_chartCompletionDerivation hk hH hcmp hVR)⟩, ?_⟩
  intro Vh hVh uth huth
  obtain ⟨hutR', rfl⟩ := huth
  have hD1 : Vh (cmp ⟨ut, hutR'⟩) = 1 := by
    have h1' : V ut ∈ C.R := by rw [hVu]; exact C.R.one_mem
    rw [hVh _ h1']
    have e : (⟨V ut, h1'⟩ : C.R) = 1 := Subtype.ext hVu
    rw [e, map_one]
  have hutw : (⟨ut, hutR'⟩ : C.R) = ⟨w0, hw0R⟩ * C.u p0 := Subtype.ext (by simpa using hutE)
  have hcu : cmp (C.u p0) = MvPowerSeries.X (Sum.inr (Sum.inr p0) : ChartVars C) := hcmp.2 (Sum.inr (Sum.inr p0))
  have huthX : cmp ⟨ut, hutR'⟩ = cmp ⟨w0, hw0R⟩ * MvPowerSeries.X (Sum.inr (Sum.inr p0) : ChartVars C) := by rw [hutw, map_mul, hcu]
  have hum : cmp ⟨ut, hutR'⟩ ∈ varsIdeal (ChartVars C) C.κ := by
    rw [huthX]; exact Ideal.mul_mem_left _ _ (X_mem_varsIdeal _)
  have hiter : ∀ (j : ℕ) (y : C.R), cmp ((derivationRestrictChart C V hVR)^[j] y) = (⇑Vh)^[j] (cmp y) := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hVh _ (hVR _ (Subtype.property _))]
      rfl
  have hcoe : ∀ (j : ℕ) (y : C.R), (((derivationRestrictChart C V hVR)^[j] y : C.R) : E) = (⇑V)^[j] (y : E) := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  refine ⟨⟨exponentialFlow_add hum hD1, exponentialFlow_mul hum hD1, exponentialFlow_one hum hD1, fun N f hf => exponentialFlow_mem_pow hum f N hf,
    derivation_exponentialFlow_eq_zero hum hD1, exponentialFlow_sub_self_mem_span hum, fun f hf => exponentialFlow_of_derivation_eq_zero hum hD1 hf, exponentialFlow_eq_zero_iff hum hD1, ?_, ?_⟩,
    ⟨fun f N => sub_sum_exponentialFlowTaylorTerm_mem_span_pow hum hD1 N f, fun a ha hs j => eq_zero_of_sum_mul_pow_mem_span_pow hum hD1 j a ha hs, hD1⟩, ?_, ?_⟩
  ·
    intro z
    show exponentialFlow Vh (cmp ⟨ut, hutR'⟩) (cmp z) = 0 ↔ _
    rw [exponentialFlow_eq_zero_iff hum hD1]
    constructor
    · intro hzs
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hzs
      have hX : cmp z ∈ Ideal.span {(MvPowerSeries.X (Sum.inr (Sum.inr p0) : ChartVars C) : ChartCompletion C)} := by
        rw [← ha, huthX, ← _root_.mul_assoc]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((isCompletionMap_reflects_mem_of_isHenselizationAtOrigin hH hcmp).2 z _ hX)
      refine ⟨w0⁻¹ * b, C.R.mul_mem hw0.2.2 b.2, ?_⟩
      rw [← hb, hutE]
      show (b : E) * ((C.u p0 : C.R) : E) = _
      field_simp [hw0.2.1]
    · rintro ⟨w, hw, hzw⟩
      have e : z = ⟨ut, hutR'⟩ * ⟨w, hw⟩ := Subtype.ext (by simpa using hzw)
      rw [e, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  ·
    intro f hf N
    refine ⟨truncationEval C hk N f, ?_⟩
    show exponentialFlow Vh (cmp ⟨ut, hutR'⟩) (cmp (truncationEval C hk N f)) - f ∈ varsIdeal (ChartVars C) C.κ ^ N
    rw [isCompletionMap_map_truncationEval hcmp]
    exact exponentialFlow_truncTotal_sub_mem_pow hum hD1 f hf N
  ·
    intro v hv
    have hb : ∃ b, C.vars v = C.boundary b := by
      rcases hv with hv | ⟨i, rfl⟩
      · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.mp hv
        exact ⟨.inl i, rfl⟩
      · exact ⟨.inr i, rfl⟩
    obtain ⟨b, hbv⟩ := hb
    obtain ⟨w, hw, hw'⟩ := hVlam.2 b
    have hVv : V (C.vars v) ∈ C.R := hVR _ (C.vars v).2
    have e : (⟨V (C.vars v), hVv⟩ : C.R) = C.vars v * ⟨w, hw⟩ := Subtype.ext (by
      show V ((C.vars v : C.R) : E) = ((C.vars v : C.R) : E) * w
      rw [hbv]; exact hw')
    have hlog' : Vh (MvPowerSeries.X v) = cmp ⟨w, hw⟩ * MvPowerSeries.X v := by
      rw [← hcmp.2 v, hVh _ hVv, e, map_mul]; ring
    exact exists_unit_exponentialFlow_X_of_logCoordinate hum v _ hlog'
  ·
    intro N z fh hfh
    obtain ⟨hph, rfl⟩ := hfh
    let T : C.R := ∑ j ∈ Finset.range (N + 1), algebraMap k C.R ((Nat.factorial j : k)⁻¹) *
      ((-⟨ut, hutR'⟩) ^ j * (derivationRestrictChart C V hVR)^[j] z)
    have hT : ((T : C.R) : E) = truncatedFlow V ut N z := by
      simp only [T, truncatedFlow]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcoe, div_eq_mul_inv, inv_natFactorial_eq_algebraMap (k := k)]
      ring
    have e1 : cmp ⟨truncatedFlow V ut N z, hph⟩ = ∑ j ∈ Finset.range (N + 1), exponentialFlowTerm Vh (cmp ⟨ut, hutR'⟩) j (cmp z) := by
      have : (⟨truncatedFlow V ut N z, hph⟩ : C.R) = T := Subtype.ext hT.symm
      rw [this]
      simp only [T, map_sum, map_mul, map_pow, map_neg, hiter, isCompletionMap_map_algebraMap hcmp hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold exponentialFlowTerm
      rw [MvPowerSeries.algebraMap_apply, map_inv₀, map_natCast]
    rw [e1]
    have := neg_mem (exponentialFlow_sub_partialSum_mem_span_pow (D := Vh) hum (cmp z) (N + 1))
    rwa [neg_sub] at this

end Foliation.AllRanks.Local.Slicing
