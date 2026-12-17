import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.CoordinateMapAndZeroingVariables
section

open MvPolynomial

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap {Λ A : Type*} [CommRing Λ] [CommRing A] [Algebra Λ A] {m d : ℕ}
    (x : Fin m → A) (w : Fin d → A) : MvPolynomial (Fin (m + d)) Λ →ₐ[Λ] A :=
  MvPolynomial.aeval (Fin.append x w)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_int_sub_mem (M : Submonoid ℤ) {Λ : Type*} [CommRing Λ] [Algebra ℤ Λ] [IsLocalization M Λ]
    (p : ℕ) [hp : Fact p.Prime] (hpu : ¬ IsUnit (p : Λ)) (a : Λ) :
    ∃ n : ℤ, a - (n : Λ) ∈ Ideal.span {(p : Λ)} := by
  obtain ⟨⟨n, s⟩, h⟩ := IsLocalization.mk'_surjective M a
  have hs : ¬ ((p : ℤ) ∣ (s : ℤ)) := by
    rintro ⟨t, ht⟩
    apply hpu
    have hu := IsLocalization.map_units Λ s
    rw [ht, map_mul] at hu
    simp only [eq_intCast, Int.cast_natCast] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hcop : IsCoprime (s : ℤ) (p : ℤ) := (Int.isCoprime_iff_gcd_eq_one).2 ?_
  · obtain ⟨u, v, huv⟩ := hcop
    refine ⟨n * u, ?_⟩
    have has : a * ((s : ℤ) : Λ) = (n : Λ) := by
      rw [← h]
      have := IsLocalization.mk'_spec Λ n s
      simpa [eq_intCast] using this
    have huv' : (u : Λ) * ((s : ℤ) : Λ) + (v : Λ) * (p : Λ) = 1 := by
      have := congrArg (Int.cast : ℤ → Λ) huv
      push_cast at this
      exact this
    have : a - ((n * u : ℤ) : Λ) = (p : Λ) * (a * v) := by
      push_cast
      rw [← has]
      linear_combination (-a) * huv'
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have := Int.gcd_dvd_left (s : ℤ) (p : ℤ)
    rcases (Nat.dvd_prime hp.out).1 (by
      have h2 := Int.gcd_dvd_right (s : ℤ) (p : ℤ)
      exact Int.natCast_dvd_natCast.mp (by simpa using h2)) with h1 | h1
    · exact h1
    · exfalso; apply hs
      have h3 := Int.gcd_dvd_left (s : ℤ) (p : ℤ)
      rw [h1] at h3
      exact h3

section

variable {Λ A : Type*} [CommRing Λ] [CommRing A] [Algebra Λ A]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars (m d : ℕ) : MvPolynomial (Fin (m + d)) Λ →ₐ[Λ] MvPolynomial (Fin d) Λ :=
  aeval (Fin.append (fun _ : Fin m => (0 : MvPolynomial (Fin d) Λ)) X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars_X_castAdd (m d : ℕ) (i : Fin m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars (Λ := Λ) m d (X (Fin.castAdd d i)) = 0 := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars_X_natAdd (m d : ℕ) (j : Fin d) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars (Λ := Λ) m d (X (Fin.natAdd m j)) = X j := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.sub_rename_zeroFirstVars_mem_span (m d : ℕ) (h : MvPolynomial (Fin (m + d)) Λ) :
    h - rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d h) ∈
      Ideal.span (Set.range fun i : Fin m => (X (Fin.castAdd d i) : MvPolynomial (Fin (m + d)) Λ)) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars]
  | add f g hf hg =>
    have e : f + g - rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d (f + g)) =
        (f - rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d f)) + (g - rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d g)) := by
      simp only [map_add]; ring
    rw [e]; exact Ideal.add_mem _ hf hg
  | mul_X f i hf =>
    have e : f * X i - rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d (f * X i)) =
        (f - rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d f)) * X i +
          rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d f) * (X i - rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d (X i))) := by
      simp only [map_mul]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ ?_)
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars_X_castAdd, map_zero, sub_zero]; exact Ideal.subset_span ⟨i, rfl⟩
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars_X_natAdd, rename_X, sub_self]; exact Ideal.zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap_rename {m d : ℕ} (x : Fin m → A) (w : Fin d → A) (g : MvPolynomial (Fin d) Λ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap x w (rename (Fin.natAdd m) g) = aeval w g := by
  have e : Fin.append x w ∘ Fin.natAdd m = w := by funext j; simp
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap, aeval_rename, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.span_C_natCast_eq_map (d : ℕ) (p : ℕ) :
    Ideal.span {(C (p : Λ) : MvPolynomial (Fin d) Λ)} =
      Ideal.map (C : Λ →+* MvPolynomial (Fin d) Λ) (Ideal.span {(p : Λ)}) := by
  rw [Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_span_C_p_of_aeval_mem (p : ℕ) [Fact p.Prime] (q : Ideal A) [q.IsPrime] [Algebra (ZMod p) q.ResidueField] {d : ℕ}
    (w : Fin d → A) (hpq : (p : A) ∈ q)
    (hΛ : ∀ a : Λ, ∃ n : ℤ, a - (n : Λ) ∈ Ideal.span {(p : Λ)})
    (hw : AlgebraicIndependent (ZMod p) (fun j => algebraMap A q.ResidueField (w j)))
    (g : MvPolynomial (Fin d) Λ) (hg : aeval w g ∈ q) : g ∈ Ideal.span {(C (p : Λ))} := by
  classical
  choose N hN using hΛ
  let N' : Λ → ℤ := fun a => if a = 0 then 0 else N a
  have hN' : ∀ a, a - (N' a : Λ) ∈ Ideal.span {(p : Λ)} := by
    intro a
    by_cases ha : a = 0
    · simp [N', ha]
    · simpa [N', ha] using hN a
  let f : MvPolynomial (Fin d) ℤ := ∑ s ∈ g.support, monomial s (N' (coeff s g))
  have hcoeff : ∀ s, coeff s f = N' (coeff s g) := by
    intro s
    simp only [f, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · rw [mem_support_iff, not_not] at hs
      simp [N', hs]
  have h1 : g - map (Int.castRingHom Λ) f ∈ Ideal.span {(C (p : Λ))} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.span_C_natCast_eq_map, MvPolynomial.mem_map_C_iff]
    intro s
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_map, hcoeff]
    simpa using hN' (coeff s g)
  have hCp : Ideal.span {(C (p : Λ) : MvPolynomial (Fin d) Λ)} ≤ q.comap (aeval w).toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa using hpq
  have h2 : algebraMap A q.ResidueField (aeval w (map (Int.castRingHom Λ) f)) = 0 := by
    rw [Ideal.algebraMap_residueField_eq_zero]
    have h3 : aeval w (g - map (Int.castRingHom Λ) f) ∈ q := hCp h1
    rw [map_sub] at h3
    have := q.sub_mem hg h3
    simpa using this
  have h3 : algebraMap A q.ResidueField (aeval w (map (Int.castRingHom Λ) f)) =
      aeval (fun j => algebraMap A q.ResidueField (w j)) (map (Int.castRingHom (ZMod p)) f) := by
    have := congrArg (fun φ : MvPolynomial (Fin d) ℤ →+* q.ResidueField => φ f)
      (MvPolynomial.ringHom_ext
        (f := (algebraMap A q.ResidueField).comp
          ((aeval w).toRingHom.comp (map (Int.castRingHom Λ))))
        (g := (aeval (fun j => algebraMap A q.ResidueField (w j))).toRingHom.comp
          (map (Int.castRingHom (ZMod p))))
        (fun r => by simp) (fun j => by simp))
    simpa using this
  have h4 : map (Int.castRingHom (ZMod p)) f = 0 :=
    hw.eq_zero_of_aeval_eq_zero _ (by rw [← h3, h2])
  have h5 : map (Int.castRingHom Λ) f ∈ Ideal.span {(C (p : Λ))} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.span_C_natCast_eq_map, MvPolynomial.mem_map_C_iff]
    intro s
    have hs := congrArg (coeff s) h4
    rw [coeff_map, MvPolynomial.coeff_zero_apply, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hs
    obtain ⟨c, hc⟩ := hs
    rw [coeff_map, hc, eq_intCast]
    push_cast
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have := Ideal.add_mem _ h1 h5
  simpa using this

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.comap_coordMap_eq {Λ A : Type*} [CommRing Λ] [CommRing A] [Algebra Λ A] (p : ℕ) [Fact p.Prime]
    (q : Ideal A) [q.IsPrime] [Algebra (ZMod p) q.ResidueField] {m d : ℕ} (x : Fin m → A) (w : Fin d → A)
    (hpq : (p : A) ∈ q) (hxq : ∀ i, x i ∈ q)
    (hΛ : ∀ a : Λ, ∃ n : ℤ, a - (n : Λ) ∈ Ideal.span {(p : Λ)})
    (hw : AlgebraicIndependent (ZMod p) (fun j => algebraMap A q.ResidueField (w j))) :
    q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap (Λ := Λ) x w).toRingHom =
      Ideal.span (insert (C (p : Λ)) (Set.range fun i : Fin m => X (Fin.castAdd d i))) := by
  apply le_antisymm
  · intro h hh
    rw [Ideal.mem_comap] at hh
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.sub_rename_zeroFirstVars_mem_span (Λ := Λ) m d h
    have hI1 : Ideal.span (Set.range fun i : Fin m =>
        (X (Fin.castAdd d i) : MvPolynomial (Fin (m + d)) Λ)) ≤
        Ideal.span (insert (C (p : Λ)) (Set.range fun i : Fin m => X (Fin.castAdd d i))) :=
      Ideal.span_mono (Set.subset_insert _ _)
    have hIq : Ideal.span (Set.range fun i : Fin m =>
        (X (Fin.castAdd d i) : MvPolynomial (Fin (m + d)) Λ)) ≤ q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap (Λ := Λ) x w).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap] using hxq i
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap (Λ := Λ) x w (rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d h)) ∈ q := by
      have h3 := hIq h1
      rw [Ideal.mem_comap] at h3
      have := q.sub_mem hh h3
      simpa using this
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap_rename] at h2
    have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_span_C_p_of_aeval_mem p q w hpq hΛ hw _ h2
    have h5 : rename (Fin.natAdd m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.zeroFirstVars m d h) ∈
        Ideal.span (insert (C (p : Λ)) (Set.range fun i : Fin m =>
          (X (Fin.castAdd d i) : MvPolynomial (Fin (m + d)) Λ))) := by
      have hle : Ideal.map (rename (Fin.natAdd m) : MvPolynomial (Fin d) Λ →ₐ[Λ] _).toRingHom
          (Ideal.span {(C (p : Λ))}) ≤
          Ideal.span (insert (C (p : Λ)) (Set.range fun i : Fin m =>
            (X (Fin.castAdd d i) : MvPolynomial (Fin (m + d)) Λ))) := by
        rw [Ideal.map_span, Ideal.span_le, Set.image_singleton, Set.singleton_subset_iff]
        exact Ideal.subset_span (by simp)
      exact hle (Ideal.mem_map_of_mem _ h4)
    have := Ideal.add_mem _ (hI1 h1) h5
    simpa using this
  · rw [Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap] using hpq
    · simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap] using hxq i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.isSeparable_of_subset_range {κ0 κ : Type*} [Field κ0] [Field κ] [Algebra κ0 κ] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) κ] (S : Set κ) (hS : S ⊆ Set.range (algebraMap κ0 κ))
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin (ZMod p) S) κ) : Algebra.IsSeparable κ0 κ := by
  let E : IntermediateField (ZMod p) κ := Subfield.toIntermediateField (algebraMap κ0 κ).fieldRange
    (fun r => by
      rw [← ZMod.natCast_zmod_val r, map_natCast]
      exact natCast_mem _ _)
  have hLE : IntermediateField.adjoin (ZMod p) S ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    obtain ⟨y, rfl⟩ := hS hs
    exact ⟨y, rfl⟩
  let _ : Algebra (IntermediateField.adjoin (ZMod p) S) E := (IntermediateField.inclusion hLE).toAlgebra
  have : IsScalarTower (IntermediateField.adjoin (ZMod p) S) E κ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable E κ :=
    Algebra.isSeparable_tower_top_of_isSeparable (IntermediateField.adjoin (ZMod p) S) E κ
  let f : κ0 →+* E := (algebraMap κ0 κ).codRestrict E (fun z => ⟨z, rfl⟩)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => (algebraMap κ0 κ).injective (congrArg Subtype.val hab), ?_⟩
    rintro ⟨y, ⟨z, rfl⟩⟩
    exact ⟨z, rfl⟩
  let e : κ0 ≃+* E := RingEquiv.ofBijective f hf
  let _ : Algebra E κ0 := e.symm.toRingHom.toAlgebra
  have : IsScalarTower E κ0 κ := IsScalarTower.of_algebraMap_eq (fun y => by
    change (y : κ) = algebraMap κ0 κ (e.symm y)
    have : f (e.symm y) = y := e.apply_symm_apply y
    exact (congrArg Subtype.val this).symm)
  exact Algebra.isSeparable_tower_top_of_isSeparable E κ0 κ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.isUnramifiedAt_coordMap {Λ A : Type*} [CommRing Λ] [CommRing A] [Algebra Λ A] [Algebra.FiniteType Λ A] (p : ℕ) [Fact p.Prime]
    (q : Ideal A) [q.IsPrime] [Algebra (ZMod p) q.ResidueField] {m d : ℕ} (x : Fin m → A) (w : Fin d → A)
    (_hpq : (p : A) ∈ q) (hxq : ∀ i, x i ∈ q)
    (hmax : q.map (algebraMap A (Localization.AtPrime q)) =
      Ideal.span (Set.range fun i => algebraMap A (Localization.AtPrime q) (x i)))
    (hsep : Algebra.IsSeparable
      (IntermediateField.adjoin (ZMod p) (Set.range fun j => algebraMap A q.ResidueField (w j)))
      q.ResidueField) :
    letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap (Λ := Λ) x w).toRingHom.toAlgebra
    Algebra.IsUnramifiedAt (MvPolynomial (Fin (m + d)) Λ) q := by
  let _ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap (Λ := Λ) x w).toRingHom.toAlgebra
  have : IsScalarTower Λ (MvPolynomial (Fin (m + d)) Λ) A :=
    IsScalarTower.of_algebraMap_eq (fun a => ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap (Λ := Λ) x w).commutes a).symm)
  have : Algebra.FiniteType (MvPolynomial (Fin (m + d)) Λ) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType Λ _ A
  let p0 := q.under (MvPolynomial (Fin (m + d)) Λ)
  let _ := Localization.AtPrime.algebraOfLiesOver p0 q
  rw [Algebra.isUnramifiedAt_iff_map_eq (MvPolynomial (Fin (m + d)) Λ) p0 q]
  refine ⟨?_, ?_⟩
  · refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.isSeparable_of_subset_range p _ ?_ hsep
    rintro _ ⟨j, rfl⟩
    refine ⟨algebraMap (MvPolynomial (Fin (m + d)) Λ) p0.ResidueField (X (Fin.natAdd m j)), ?_⟩
    have hw : w j = algebraMap (MvPolynomial (Fin (m + d)) Λ) A (X (Fin.natAdd m j)) := by
      simp [RingHom.algebraMap_toAlgebra, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap]
    show _ = algebraMap A q.ResidueField (w j)
    rw [hw, IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + d)) Λ) (Localization.AtPrime p0)
      p0.ResidueField, IsScalarTower.algebraMap_apply A (Localization.AtPrime q) q.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_eq]
    simp [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq, Localization.localRingHom_to_map]
  · rw [← Localization.AtPrime.map_eq_maximalIdeal,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin (m + d)) Λ) A (Localization.AtPrime q),
      ← Ideal.map_map]
    apply le_antisymm
    · exact Ideal.map_mono Ideal.map_comap_le
    · rw [hmax, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hX : (X (Fin.castAdd d i) : MvPolynomial (Fin (m + d)) Λ) ∈ p0 := by
        change algebraMap _ A (X (Fin.castAdd d i)) ∈ q
        simpa [RingHom.algebraMap_toAlgebra, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap] using hxq i
      have : x i = algebraMap (MvPolynomial (Fin (m + d)) Λ) A (X (Fin.castAdd d i)) := by
        simp [RingHom.algebraMap_toAlgebra, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap]
      show algebraMap A (Localization.AtPrime q) (x i) ∈ _
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hX)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.CoordinateMapAndZeroingVariables
