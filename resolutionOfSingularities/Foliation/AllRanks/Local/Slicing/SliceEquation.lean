import Foliation.AllRanks.Local.Slicing.SliceEquationLemmas

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

theorem roots_nodup_of_irreducible_over_adjoin_algebraicIndependent {k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E] {j : ℕ}
    (e : Fin j → E) (he : AlgebraicIndependent k e) (P : Polynomial (Algebra.adjoin k (Set.range e)))
    (hP : Irreducible P) (hdeg : P.natDegree ≠ 0) :
    (P.map (algebraMap (Algebra.adjoin k (Set.range e)) E)).roots.Nodup := by
  classical
  let φ : MvPolynomial (Fin j) k ≃ₐ[k] Algebra.adjoin k (Set.range e) := he.aevalEquiv
  let Q : Polynomial (MvPolynomial (Fin j) k) := P.map φ.symm.toRingEquiv.toRingHom
  have hQ : Irreducible Q := by
    have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv φ.symm.toRingEquiv).toMulEquiv (x := P)).2 hP
    exact this
  have hQdeg : Q.natDegree ≠ 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective φ.symm.injective]; exact hdeg
  letI := UniqueFactorizationMonoid.strongNormalizationMonoid (α := MvPolynomial (Fin j) k)
  letI : NormalizedGCDMonoid (MvPolynomial (Fin j) k) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  let F := FractionRing (MvPolynomial (Fin j) k)
  have hprim : Q.IsPrimitive := hQ.isPrimitive hQdeg
  have hQF : Irreducible (Q.map (algebraMap _ F)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).1 hQ
  haveI : CharZero F := by
    refine charZero_of_injective_algebraMap (R := k) ?_
    exact (algebraMap k F).injective
  have hsep : (Q.map (algebraMap _ F)).Separable := hQF.separable
  let g : MvPolynomial (Fin j) k →+* E := ((Algebra.adjoin k (Set.range e)).val.comp φ.toAlgHom).toRingHom
  have hg : Function.Injective g := by
    intro a b h
    exact φ.injective (Subtype.ext h)
  let ψ : F →+* E := IsFractionRing.lift hg
  have hmap : (Q.map (algebraMap _ F)).map ψ = P.map (algebraMap (Algebra.adjoin k (Set.range e)) E) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext a
    · simp only [RingHom.coe_comp, Function.comp_apply]
      rw [IsFractionRing.lift_algebraMap]
      show ((φ (φ.symm a) : Algebra.adjoin k (Set.range e)) : E) = _
      rw [AlgEquiv.apply_symm_apply]; rfl
  rw [← hmap]
  exact Polynomial.nodup_roots (hsep.map)

section Core

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

def IsUnitMulMonomial (z : E) : Prop := ∃ w, IsUnitIn C.R w ∧ ∃ b : Fin C.r → ℤ, z = w * C.laurentMonomial b

theorem laurentMonomial_add' (hA : C.MonomialCondition) (b b' : Fin C.r → ℤ) : C.laurentMonomial (b + b') = C.laurentMonomial b * C.laurentMonomial b' := by
  show laurentMonomial (fun j => ((C.monomialParam j : C.R) : E)) (b + b') = laurentMonomial (fun j => ((C.monomialParam j : C.R) : E)) b *
    laurentMonomial (fun j => ((C.monomialParam j : C.R) : E)) b'
  exact laurentMonomial_add (xp_ne_zero C hA) b b'

theorem laurentMonomial_ne_zero' (hA : C.MonomialCondition) (b : Fin C.r → ℤ) : C.laurentMonomial b ≠ 0 := by
  show laurentMonomial (fun j => ((C.monomialParam j : C.R) : E)) b ≠ 0
  exact laurentMonomial_ne_zero (xp_ne_zero C hA) b

theorem laurentMonomial_sub' (hA : C.MonomialCondition) (b b' : Fin C.r → ℤ) : C.laurentMonomial (b - b') = C.laurentMonomial b / C.laurentMonomial b' := by
  show laurentMonomial (fun j => ((C.monomialParam j : C.R) : E)) (b - b') = laurentMonomial (fun j => ((C.monomialParam j : C.R) : E)) b /
    laurentMonomial (fun j => ((C.monomialParam j : C.R) : E)) b'
  exact laurentMonomial_sub (xp_ne_zero C hA) b b'

theorem isUnitMulMonomial_one : IsUnitMulMonomial C 1 := ⟨1, isUnitIn_one, 0, by simp [RationalChart.laurentMonomial]⟩

theorem isUnitMulMonomial_mul (hA : C.MonomialCondition) {z z' : E} (h : IsUnitMulMonomial C z) (h' : IsUnitMulMonomial C z') : IsUnitMulMonomial C (z * z') := by
  obtain ⟨w, hw, b, rfl⟩ := h
  obtain ⟨w', hw', b', rfl⟩ := h'
  refine ⟨w * w', isUnitIn_mul hw hw', b + b', ?_⟩
  rw [laurentMonomial_add' C hA]; ring

theorem monomialValue_sub (b b' : Fin C.r → ℤ) : monomialValue C (b - b') = monomialValue C b - monomialValue C b' := by
  simp only [monomialValue, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem sub_root_eq_unit_mul_laurentMonomial (hc : C.IsChart) (hA : C.MonomialCondition) [IsLocalRing C.R] {y a a' : E} {p : Fin C.c}
    (hu : ((C.u p : C.R) : E) * C.laurentMonomial (C.radiusExponent p) = y - a)
    (hcen : ∃ w : C.R, IsUnit w ∧ ∃ b : Fin C.r → ℤ, a - a' = (w : E) * C.laurentMonomial b ∧ monomialValue C b ≤ monomialValue C (C.radiusExponent p))
    (hrat : (a - a') / C.laurentMonomial (C.radiusExponent p) ∈ C.R ∨ C.laurentMonomial (C.radiusExponent p) / (a - a') ∈ C.R)
    (humax : C.u p ∈ maximalIdeal C.R) : IsUnitMulMonomial C (y - a') := by
  obtain ⟨w0, hw0, b, hab, hlat⟩ := hcen
  have hw0' : IsUnitIn C.R (w0 : E) := (isUnitIn_iff_isUnit w0.2).2 (by simpa using hw0)
  have hxr := laurentMonomial_ne_zero' C hA (C.radiusExponent p)
  set c := (a - a') / C.laurentMonomial (C.radiusExponent p) with hcdef
  have hc_eq : c = (w0 : E) * C.laurentMonomial (b - C.radiusExponent p) := by
    rw [hcdef, hab, laurentMonomial_sub' C hA, mul_div_assoc]
  have hc0 : c ≠ 0 := by rw [hc_eq]; exact mul_ne_zero hw0'.2.1 (laurentMonomial_ne_zero' C hA _)
  have hcinv : c⁻¹ ∈ C.R := by
    rcases hrat with h | h
    · have hu' := isUnitIn_of_eq_mul_laurentMonomial_of_monomialValue_nonpos C hc hA h hw0' hc_eq (by rw [monomialValue_sub]; linarith)
      exact hu'.2.2
    · rwa [hcdef, inv_div]
  have hmem : ((C.u p : C.R) : E) * c⁻¹ ∈ C.R := C.R.mul_mem (C.u p).2 hcinv
  have hnu : ¬ IsUnit (⟨((C.u p : C.R) : E) * c⁻¹, hmem⟩ : C.R) := by
    have : (⟨((C.u p : C.R) : E) * c⁻¹, hmem⟩ : C.R) = C.u p * ⟨c⁻¹, hcinv⟩ := rfl
    rw [this]
    exact Ideal.mul_mem_right _ _ humax
  have hV := isUnitIn_one_add hmem hnu
  refine ⟨(w0 : E) * (1 + ((C.u p : C.R) : E) * c⁻¹), isUnitIn_mul hw0' hV, b, ?_⟩
  have h1 : a - a' = c * C.laurentMonomial (C.radiusExponent p) := by rw [hcdef, div_mul_cancel₀ _ hxr]
  have h2 : c * C.laurentMonomial (C.radiusExponent p) = (w0 : E) * C.laurentMonomial b := by rw [← h1, hab]
  calc y - a' = (y - a) + (a - a') := by ring
    _ = ((C.u p : C.R) : E) * C.laurentMonomial (C.radiusExponent p) + c * C.laurentMonomial (C.radiusExponent p) := by rw [← hu, h1]
    _ = (1 + ((C.u p : C.R) : E) * c⁻¹) * (c * C.laurentMonomial (C.radiusExponent p)) := by field_simp; ring
    _ = _ := by rw [h2]; ring

theorem mem_scaledBoundaryField_of_mem_K (ep : Fin C.r ⊕ Fin D.numBoundary → E) {z : E} (hz : z ∈ D.K) : z ∈ scaledBoundaryField C ep := by
  show z ∈ (IntermediateField.adjoin D.K (Set.range (scaledBoundary C ep)))
  exact (IntermediateField.adjoin D.K _).algebraMap_mem ⟨z, hz⟩

theorem zs_mem_scaledBoundaryField (ep : Fin C.r ⊕ Fin D.numBoundary → E) (b : Fin C.r ⊕ Fin D.numBoundary) : scaledBoundary C ep b ∈ scaledBoundaryField C ep := by
  show scaledBoundary C ep b ∈ (IntermediateField.adjoin D.K (Set.range (scaledBoundary C ep)))
  exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩

theorem laurentMonomial_mem_scaledBoundaryField (ep : Fin C.r ⊕ Fin D.numBoundary → E) (c : Fin C.r ⊕ Fin D.numBoundary → ℤ) :
    laurentMonomial (scaledBoundary C ep) c ∈ scaledBoundaryField C ep :=
  prod_mem fun b _ => zpow_mem (zs_mem_scaledBoundaryField C ep b) _

end Core

section Slice

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (C : RationalChart D)

theorem sliceEquation_of_baseElement_eq_unit_mul_laurentMonomial (hrat : C.IsOfRationalType) (hn : ∀ i, D.n i ≠ 0) {ep : Fin C.r ⊕ Fin D.numBoundary → E}
    {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ} (h1 : SecondGradingData C ep M1 N1) (hR : SecondGradingInChart C ep) (p0 : Fin C.c)
    {k1 : E} (hk1 : k1 ∈ D.K) {W : E} (hW : IsUnitIn C.R W) {c : Fin C.r ⊕ Fin D.numBoundary → ℤ}
    (hkey : k1 = W * laurentMonomial (scaledBoundary C ep) c * ((C.u p0 : C.R) : E)) (hca : C.center p0 ≠ 0 → ∀ i, c (.inr i) = 0) :
    SliceEquation C ep p0 k1 (-c) := by
  classical
  obtain ⟨hc, hA, -, -, -⟩ := hrat
  have hH := hc.isHenselizationAtOrigin
  obtain ⟨-, hHL, hy, -, -⟩ := id hH
  haveI : IsLocalRing C.R := hHL.toIsLocalRing
  have hep : ∀ b, IsUnitIn C.R (ep b) := isUnitIn_ep C hA h1 hR.1
  have hzs : ∀ b, scaledBoundary C ep b ≠ 0 := zs_ne_zero C hA hn fun b => (hep b).2.1
  have hu0 : ((C.u p0 : C.R) : E) ≠ 0 := u_ne_zero C hH p0
  have hZ := laurentMonomial_ne_zero hzs c
  have hutEq : k1 * laurentMonomial (scaledBoundary C ep) (-c) = W * ((C.u p0 : C.R) : E) := by
    rw [hkey, laurentMonomial_neg]; field_simp
  have hutR : k1 * laurentMonomial (scaledBoundary C ep) (-c) ∈ C.R := hutEq ▸ C.R.mul_mem hW.1 (C.u p0).2
  have hutK : k1 * laurentMonomial (scaledBoundary C ep) (-c) ∈ scaledBoundaryField C ep :=
    mul_mem (mem_scaledBoundaryField_of_mem_K C ep hk1) (laurentMonomial_mem_scaledBoundaryField C ep _)
  have hutS : k1 * laurentMonomial (scaledBoundary C ep) (-c) ∈ scaledBoundaryNormalization C ep := (hR.2.2.2.1 _).1 ⟨hutR, hutK⟩
  have hSR : scaledBoundaryNormalization C ep ≤ C.R := fun z hz => ((hR.2.2.2.1 z).2 hz).1
  have humax : C.u p0 ∈ maximalIdeal C.R := hy (.inr (.inr p0))
  refine ⟨hk1, ?_, ⟨W, hW, hutEq⟩, hutS, ?_⟩
  · rw [hkey]; exact mul_ne_zero (mul_ne_zero hW.2.1 hZ) hu0
  refine ⟨?_, fun ha i => by simp [hca ha i]⟩
  refine isPartOfRegularParams_extend_of_not_mem_span h1.2.2.2.2.2.2.2.1 hutS ?_ ?_
  · intro hU
    have hUR := isUnitIn_mono hSR hU
    have : IsUnitIn C.R ((C.u p0 : C.R) : E) := by
      have e : ((C.u p0 : C.R) : E) = W⁻¹ * (k1 * laurentMonomial (scaledBoundary C ep) (-c)) := by
        rw [hutEq]; field_simp [hW.2.1]
      rw [e]; exact isUnitIn_mul (isUnitIn_inv hW) hUR
    have := (isUnitIn_iff_isUnit (C.u p0).2).1 this
    exact humax (by simpa using this)
  · intro a ha s cg g hcg hg heq

    have hmR : ∀ z, IsInMaximalIdeal (scaledBoundaryNormalization C ep) z → ∀ hz : z ∈ C.R, (⟨z, hz⟩ : C.R) ∈ maximalIdeal C.R := by
      intro z hz hzR
      have h := (hR.2.2.2.2 ⟨z, hzR⟩).2 (Ideal.subset_span hz)
      intro hu
      exact h.2 ((isUnitIn_iff_isUnit hzR).2 hu)
    set J : Ideal C.R := Ideal.span (Set.range C.boundary) ⊔ maximalIdeal C.R ^ 2 with hJ
    have haR : ∀ i, a i * ep i ∈ C.R := fun i => C.R.mul_mem (hSR (ha i)) (hep i).1
    have hcR : ∀ j, cg j ∈ C.R := fun j => hSR (hcg j).1
    have hgR : ∀ j, g j ∈ C.R := fun j => hSR (hg j).1
    have hsum : (⟨k1 * laurentMonomial (scaledBoundary C ep) (-c), hutR⟩ : C.R) =
        ∑ i, (⟨a i * ep i, haR i⟩ : C.R) * C.boundary i + ∑ j, (⟨cg j, hcR j⟩ : C.R) * ⟨g j, hgR j⟩ := by
      apply Subtype.ext
      push_cast
      rw [heq]
      simp only [scaledBoundary, chartBoundary, mul_assoc]
    have hmemJ : (⟨k1 * laurentMonomial (scaledBoundary C ep) (-c), hutR⟩ : C.R) ∈ J := by
      rw [hsum]
      refine Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => ?_) (Ideal.sum_mem _ fun j _ => ?_)
      · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · refine Ideal.mem_sup_right ?_
        rw [pow_two]
        exact Ideal.mul_mem_mul (hmR _ (hcg j) _) (hmR _ (hg j) _)
    have hWinv : W⁻¹ ∈ C.R := hW.2.2
    have hue : C.u p0 = (⟨W⁻¹, hWinv⟩ : C.R) * ⟨k1 * laurentMonomial (scaledBoundary C ep) (-c), hutR⟩ := by
      apply Subtype.ext
      show ((C.u p0 : C.R) : E) = W⁻¹ * (k1 * laurentMonomial (scaledBoundary C ep) (-c))
      rw [hutEq]; field_simp [hW.2.1]
    exact u_not_mem_span_bdy_sup_maximalIdeal_sq C hH p0 (hue ▸ Ideal.mul_mem_left _ _ hmemJ)

end Slice

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sliceEquation_holds : SliceEquationExists k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hS _ M1 N1 ep h1 hR hcomp
  classical
  obtain ⟨hc, hA, hB, -, -⟩ := hS.isOfRationalType
  have hn := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hS.satisfiesConditionsWithoutDensity
  have hH := hc.isHenselizationAtOrigin
  obtain ⟨-, hHL, hy, -, -⟩ := id hH
  haveI : IsLocalRing C.R := hHL.toIsLocalRing
  haveI : IsAlgClosed E := hS.satisfiesConditionsWithoutDensity.isAlgClosed
  have hep : ∀ b, IsUnitIn C.R (ep b) := isUnitIn_ep C hA h1 hR.1
  have hep0 : ∀ b, ep b ≠ 0 := fun b => (hep b).2.1
  have hzs : ∀ b, scaledBoundary C ep b ≠ 0 := zs_ne_zero C hA hn hep0
  have humax : C.u p0 ∈ maximalIdeal C.R := hy (.inr (.inr p0))

  have hxz : ∀ b : Fin C.r → ℤ, ∃ V, IsUnitIn C.R V ∧ C.laurentMonomial b = V * laurentMonomial (scaledBoundary C ep) (Sum.elim b 0) := by
    intro b
    refine ⟨(∏ j, ep (.inl j) ^ b j)⁻¹, isUnitIn_inv (isUnitIn_prod _ _ fun j _ => isUnitIn_zpow (hep _) _), ?_⟩
    exact laurentMonomial_eq_inv_prod_mul_laurentMonomial C ep hep0 b
  suffices hcore : ∃ k1 ∈ D.K, ∃ W, IsUnitIn C.R W ∧ ∃ c : Fin C.r ⊕ Fin D.numBoundary → ℤ,
      k1 = W * laurentMonomial (scaledBoundary C ep) c * ((C.u p0 : C.R) : E) ∧ (C.center p0 ≠ 0 → ∀ i, c (.inr i) = 0) by
    obtain ⟨k1, hk1, W, hW, c, hkey, hca⟩ := hcore
    exact ⟨k1, -c, sliceEquation_of_baseElement_eq_unit_mul_laurentMonomial C hS.isOfRationalType hn h1 hR p0 hk1 hW hkey hca⟩
  obtain ⟨hu, hyhom, hcase⟩ := hB p0
  by_cases ha : C.center p0 = 0
  ·
    obtain ⟨k₀, hk₀, al0, hy0⟩ := hyhom
    obtain ⟨w2, hw2, hw2eq⟩ := hcomp.2 al0
    obtain ⟨V, hV, hVeq⟩ := hxz (C.radiusExponent p0)
    refine ⟨k₀, hk₀, w2⁻¹ * V, isUnitIn_mul (isUnitIn_inv hw2) hV, Sum.elim (C.radiusExponent p0) 0 - boundaryExponentSum C al0, ?_,
      fun h => absurd ha h⟩
    rw [ha, sub_zero, hy0, hVeq] at hu
    have hnal : (∏ i, D.n i ^ al0 i) = laurentMonomial D.n al0 := rfl
    rw [hnal, hw2eq] at hu
    rw [laurentMonomial_sub hzs]
    have h2 := laurentMonomial_ne_zero hzs (boundaryExponentSum C al0)
    have hw20 := hw2.2.1
    field_simp
    linear_combination (-(1 : E)) * hu
  ·
    obtain ⟨hyK, heK, hind, hirr, haroot, -, hlc, hdiff⟩ := hcase.resolve_left ha
    set Pm := (C.centerPoly p0).map (algebraMap (Algebra.adjoin k (Set.range (C.centerParam p0))) E) with hPm
    have hPne : C.centerPoly p0 ≠ 0 := hirr.ne_zero
    have hinj : Function.Injective (algebraMap (Algebra.adjoin k (Set.range (C.centerParam p0))) E) := Subtype.val_injective
    have hPmne : Pm ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hPne
    have haR : C.center p0 ∈ Pm.roots := by
      rw [Polynomial.mem_roots hPmne, Polynomial.IsRoot, hPm, Polynomial.eval_map_algebraMap]; exact haroot
    have hdeg : (C.centerPoly p0).natDegree ≠ 0 := by
      have h1' := Polynomial.card_roots' Pm
      have h2' : 0 < Multiset.card Pm.roots := Multiset.card_pos_iff_exists_mem.2 ⟨_, haR⟩
      rw [show Pm.natDegree = (C.centerPoly p0).natDegree from Polynomial.natDegree_map_eq_of_injective hinj _] at h1'
      omega
    have hnodup : Pm.roots.Nodup := roots_nodup_of_irreducible_over_adjoin_algebraicIndependent (C.centerParam p0) hind (C.centerPoly p0) hirr hdeg
    have hsplit : Multiset.card Pm.roots = Pm.natDegree :=
      Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits Pm)
    have heval : Pm.eval (C.y p0) = Pm.leadingCoeff * (Pm.roots.map (fun a' => C.y p0 - a')).prod := by
      conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit]
      simp [Polynomial.eval_multiset_prod, Multiset.map_map]
    rw [← Multiset.cons_erase haR, Multiset.map_cons, Multiset.prod_cons] at heval
    have hrest : IsUnitMulMonomial C ((Pm.roots.erase (C.center p0)).map (fun a' => C.y p0 - a')).prod := by
      refine Multiset.prod_induction (IsUnitMulMonomial C) _ (fun _ _ => isUnitMulMonomial_mul C hA) (isUnitMulMonomial_one C) ?_
      intro z hz
      obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 hz
      have ha'ne : a' ≠ C.center p0 := ((hnodup.mem_erase_iff).1 ha').1
      have ha'R : a' ∈ Pm.roots := Multiset.mem_of_mem_erase ha'
      exact sub_root_eq_unit_mul_laurentMonomial C hc hA hu (hS.centre_separated ha a' ha'R ha'ne)
        ((hdiff _ haR _ ha'R (Ne.symm ha'ne)).2) humax
    obtain ⟨wl, hwl, bl, hlceq⟩ := hlc
    obtain ⟨W', hW', B, hBeq⟩ := hrest
    obtain ⟨V, hV, hVeq⟩ := hxz (bl + C.radiusExponent p0 + B)
    have hwl' : IsUnitIn C.R (wl : E) := (isUnitIn_iff_isUnit wl.2).2 (by simpa using hwl)
    refine ⟨Pm.eval (C.y p0), ?_, (wl : E) * W' * V, isUnitIn_mul (isUnitIn_mul hwl' hW') hV,
      Sum.elim (bl + C.radiusExponent p0 + B) 0, ?_, fun _ i => rfl⟩
    ·
      rw [Polynomial.eval_eq_sum_range]
      refine sum_mem fun i _ => mul_mem ?_ (pow_mem hyK _)
      rw [hPm, Polynomial.coeff_map]
      have hle : Algebra.adjoin k (Set.range (C.centerParam p0)) ≤ D.K.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact heK i)
      exact hle ((C.centerPoly p0).coeff i).2
    · rw [heval, hlceq, hBeq]
      rw [laurentMonomial_add' C hA, laurentMonomial_add' C hA] at hVeq
      rw [← hu]
      have e1 : (wl : E) * C.laurentMonomial bl * (((C.u p0 : C.R) : E) * C.laurentMonomial (C.radiusExponent p0) * (W' * C.laurentMonomial B)) =
          (wl : E) * W' * (C.laurentMonomial bl * C.laurentMonomial (C.radiusExponent p0) * C.laurentMonomial B) * ((C.u p0 : C.R) : E) := by ring
      rw [e1, hVeq]; ring

end Foliation.AllRanks.Local.Slicing
