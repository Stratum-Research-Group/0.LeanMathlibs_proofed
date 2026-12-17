import Mathlib
namespace Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.BaseChangeOfAdjoinedAlgebras
open TensorProduct

universe u

section

section

variable {A A'' K K' : Type u} [CommRing A] [CommRing A''] [Field K] [Field K'] [Algebra A K]
  [IsFractionRing A K] [Algebra A A''] [Algebra A K']

private theorem tensorLift_injective (φA : K →ₐ[A] K') (ι : A'' →ₐ[A] K') (hι : Function.Injective ι) (z : K ⊗[A] A'')
    (hz : Algebra.TensorProduct.lift φA ι (fun _ _ => .all _ _) z = 0) : z = 0 := by
  have hloc : IsLocalizedModule (nonZeroDivisors A) (TensorProduct.mk A K A'' 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K _).mpr (TensorProduct.isBaseChange A A'' K)
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (nonZeroDivisors A) (TensorProduct.mk A K A'' 1) z
  simp only [Function.uncurry_apply_pair] at hz ⊢
  have h1 := IsLocalizedModule.mk'_cancel' (TensorProduct.mk A K A'' 1) y s
  have h2 : Algebra.TensorProduct.lift φA ι (fun _ _ => .all _ _) ((TensorProduct.mk A K A'' 1) y) = 0 := by
    rw [← h1, Submonoid.smul_def, map_smul, hz, smul_zero]
  rw [TensorProduct.mk_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h2
  have hy : y = 0 := hι (by rw [h2, map_zero])
  subst hy
  exact IsLocalizedModule.mk'_zero _ _

private theorem tensorLift_mapAlgHom_injective {G : Type*} [AddCommMonoid G] (φA : K →ₐ[A] K') (ι : A'' →ₐ[A] K')
    (hι : Function.Injective ι) :
    Function.Injective (Algebra.TensorProduct.lift (AddMonoidAlgebra.mapAlgHom G φA)
      ((AddMonoidAlgebra.singleZeroAlgHom (R := A) (M := G)).comp ι) (fun _ _ => .all _ _)) := by
  classical
  rw [injective_iff_map_eq_zero]
  let L : AddMonoidAlgebra K G ⊗[A] A'' ≃ₗ[A] (G →₀ K ⊗[A] A'') :=
    (TensorProduct.congr (AddMonoidAlgebra.coeffLinearEquiv A) (LinearEquiv.refl A A'')) ≪≫ₗ
      TensorProduct.finsuppLeft A A K A'' G
  have key : ∀ z m, (Algebra.TensorProduct.lift (AddMonoidAlgebra.mapAlgHom G φA)
      ((AddMonoidAlgebra.singleZeroAlgHom (R := A) (M := G)).comp ι) (fun _ _ => .all _ _) z).coeff m =
      Algebra.TensorProduct.lift φA ι (fun _ _ => .all _ _) (L z m) := by
    intro z m
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [L, TensorProduct.finsuppLeft_apply_tmul_apply, AddMonoidAlgebra.coeff_mul_single_zero]
    | add x y hx hy => simp [hx, hy]
  intro z hz
  have hL : L z = 0 := by
    ext m
    have h := key z m
    rw [hz] at h
    exact tensorLift_injective φA ι hι _ (by rw [← h]; rfl)
  exact (LinearEquiv.map_eq_zero_iff L).mp hL

end

theorem _root_.Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.adjoin_baseChange_of_smooth {k A A' K K' : Type u} {G : Type*} [Field k] [CommRing A] [CommRing A'] [IsDomain A'] [Field K] [Field K']
    [Algebra A K] [IsFractionRing A K] [Algebra A' K'] [IsFractionRing A' K'] [Algebra k K] [Algebra k K']
    [AddCommMonoid G] (b : A →+* A') (hb : b.Smooth) (φ : K →+* K')
    (hφ : ∀ x, φ (algebraMap A K x) = algebraMap A' K' (b x)) (hk : ∀ c : k, φ (algebraMap k K c) = algebraMap k K' c)
    (a : A') (ha : a ≠ 0) (R : Subalgebra k (AddMonoidAlgebra K G))
    (hA : ∀ x : A, AddMonoidAlgebra.single 0 (algebraMap A K x) ∈ R) (S : Subalgebra k (AddMonoidAlgebra K' G))
    (hS : S = Algebra.adjoin k ((fun f : AddMonoidAlgebra K G => AddMonoidAlgebra.ofCoeff
        (Finsupp.mapRange φ φ.map_zero f.coeff)) '' (R : Set (AddMonoidAlgebra K G)) ∪
      (fun c => AddMonoidAlgebra.single 0 c) '' (Set.range (algebraMap A' K') ∪ {(algebraMap A' K' a)⁻¹})))
    (ψ : R →+* S) (hψ : ∀ x : R, ((ψ x : S) : AddMonoidAlgebra K' G) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : AddMonoidAlgebra K G).coeff)) :
    ψ.Smooth := by
  subst hS
  letI : Algebra A A' := b.toAlgebra
  have : Algebra.Smooth A A' := hb
  letI : Algebra A K' := ((algebraMap A' K').comp b).toAlgebra
  have : IsScalarTower A A' K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Smooth A' (Localization.Away a) := Algebra.Smooth.of_isLocalization_Away a
  have : Algebra.Smooth A (Localization.Away a) := Algebra.Smooth.comp A A' (Localization.Away a)
  have ha' : algebraMap A' K' a ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap A' K'), (IsFractionRing.injective A' K').eq_iff]; exact ha
  have hu : ∀ y : Submonoid.powers a, IsUnit (algebraMap A' K' y) := by
    rintro ⟨_, n, rfl⟩; rw [map_pow]; exact (isUnit_iff_ne_zero.mpr ha').pow n
  let ιr : Localization.Away a →+* K' := IsLocalization.lift hu
  have hιr : ∀ c : A', ιr (algebraMap A' (Localization.Away a) c) = algebraMap A' K' c := IsLocalization.lift_eq hu
  have hιc : ∀ x : A, ιr (algebraMap A (Localization.Away a) x) = algebraMap A K' x := by
    intro x
    rw [IsScalarTower.algebraMap_apply A A' (Localization.Away a), hιr]; rfl
  let ι : Localization.Away a →ₐ[A] K' := { ιr with commutes' := hιc }
  have hι : Function.Injective ι := by
    change Function.Injective ιr
    rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [(IsLocalization.injective (Localization.Away a) (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).eq_iff,
      (IsFractionRing.injective A' K').eq_iff]
  have hιinv : ι (IsLocalization.Away.invSelf a) = (algebraMap A' K' a)⁻¹ := by
    have h := congrArg ι (IsLocalization.Away.mul_invSelf (S := Localization.Away a) a)
    rw [map_mul, map_one] at h
    change ιr (algebraMap A' (Localization.Away a) a) * _ = 1 at h
    rw [hιr] at h
    exact eq_inv_of_mul_eq_one_right h
  let φA : K →ₐ[A] K' := { φ with commutes' := hφ }
  letI : Algebra A R := ((algebraMap A (AddMonoidAlgebra K G)).codRestrict R (fun x => hA x)).toAlgebra
  let incl : R →ₐ[A] AddMonoidAlgebra K G := { R.val.toRingHom with commutes' := fun _ => rfl }
  let Φ := Algebra.TensorProduct.lift (AddMonoidAlgebra.mapAlgHom G φA)
      ((AddMonoidAlgebra.singleZeroAlgHom (R := A) (M := G)).comp ι) (fun _ _ => .all _ _)
  let Θ : R ⊗[A] Localization.Away a →ₐ[A] AddMonoidAlgebra K' G :=
    Φ.comp (Algebra.TensorProduct.map incl (AlgHom.id A (Localization.Away a)))
  have hmap : ⇑(Algebra.TensorProduct.map incl (AlgHom.id A (Localization.Away a))) =
      ⇑(incl.toLinearMap.rTensor (Localization.Away a)) := by
    funext z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hΘinj : Function.Injective Θ := by
    intro x y h
    have hr := Module.Flat.rTensor_preserves_injective_linearMap (M := Localization.Away a)
      incl.toLinearMap Subtype.val_injective
    apply hr
    rw [← congrFun hmap x, ← congrFun hmap y]
    exact tensorLift_mapAlgHom_injective φA ι hι h
  have hΘt : ∀ x y, Θ (x ⊗ₜ y) = AddMonoidAlgebra.mapAlgHom G φA (x : AddMonoidAlgebra K G) *
      AddMonoidAlgebra.single 0 (ι y) := fun x y => by simp [Θ, Φ, incl]
  let T := Algebra.adjoin k ((fun f : AddMonoidAlgebra K G => AddMonoidAlgebra.ofCoeff
        (Finsupp.mapRange φ φ.map_zero f.coeff)) '' (R : Set (AddMonoidAlgebra K G)) ∪
      (fun c => AddMonoidAlgebra.single 0 c) '' (Set.range (algebraMap A' K') ∪ {(algebraMap A' K' a)⁻¹}))
  have hgen : ∀ x : R, AddMonoidAlgebra.mapAlgHom G φA (x : AddMonoidAlgebra K G) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : AddMonoidAlgebra K G).coeff) := fun _ => rfl
  have hsing : ∀ y, AddMonoidAlgebra.single 0 (ι y) ∈ T := by
    intro y
    obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj (Submonoid.powers a) y
    obtain ⟨n, hn⟩ := t.2
    have h1 : ι y * (algebraMap A' K' a) ^ n = algebraMap A' K' c := by
      have h := congrArg ι hct
      rw [map_mul] at h
      change ι y * ιr (algebraMap A' (Localization.Away a) t) = ιr (algebraMap A' (Localization.Away a) c) at h
      rw [hιr, hιr, ← hn, map_pow] at h
      exact h
    have h2 : ι y = algebraMap A' K' c * ((algebraMap A' K' a)⁻¹) ^ n := by
      rw [← h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha', one_pow, mul_one]
    have h3 : AddMonoidAlgebra.single (0 : G) (ι y) = AddMonoidAlgebra.single (0 : G) (algebraMap A' K' c) *
        (AddMonoidAlgebra.single (0 : G) ((algebraMap A' K' a)⁻¹)) ^ n := by
      rw [h2, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      simp
    have hmem : AddMonoidAlgebra.single 0 (algebraMap A' K' c) *
        (AddMonoidAlgebra.single 0 ((algebraMap A' K' a)⁻¹)) ^ n ∈ T := by
      refine mul_mem (Algebra.subset_adjoin ?_) (pow_mem (Algebra.subset_adjoin ?_) n)
      · exact Or.inr ⟨_, Or.inl ⟨c, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inr rfl, rfl⟩
    exact h3 ▸ hmem
  have hrange : ∀ z, Θ z ∈ T := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x y =>
      rw [hΘt]
      exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨x, x.2, (hgen x).symm⟩)) (hsing y)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hsurj : ∀ w ∈ T, ∃ z, Θ z = w := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, hf, rfl⟩ | ⟨c, hc, rfl⟩
      · exact ⟨⟨f, hf⟩ ⊗ₜ 1, by rw [hΘt, map_one, ← AddMonoidAlgebra.one_def, mul_one]; rfl⟩
      · rcases hc with ⟨c, rfl⟩ | hc
        · refine ⟨1 ⊗ₜ algebraMap A' (Localization.Away a) c, ?_⟩
          rw [hΘt]
          change _ * AddMonoidAlgebra.single 0 (ιr _) = _
          rw [hιr, OneMemClass.coe_one, map_one, one_mul]
        · rw [Set.mem_singleton_iff.mp hc]
          refine ⟨1 ⊗ₜ IsLocalization.Away.invSelf a, ?_⟩
          rw [hΘt, hιinv, OneMemClass.coe_one, map_one, one_mul]
    | algebraMap c =>
      refine ⟨algebraMap k R c ⊗ₜ 1, ?_⟩
      rw [hΘt, map_one, ← AddMonoidAlgebra.one_def, mul_one]
      change AddMonoidAlgebra.mapAlgHom G φA (AddMonoidAlgebra.single 0 (algebraMap k K c)) = _
      rw [AddMonoidAlgebra.coe_algebraMap]
      simp [φA, hk]
    | add x y _ _ hx hy =>
      obtain ⟨zx, rfl⟩ := hx; obtain ⟨zy, rfl⟩ := hy; exact ⟨zx + zy, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨zx, rfl⟩ := hx; obtain ⟨zy, rfl⟩ := hy; exact ⟨zx * zy, map_mul _ _ _⟩
  let e : R ⊗[A] Localization.Away a ≃+* T :=
    RingEquiv.ofBijective (Θ.toRingHom.codRestrict T hrange)
      ⟨fun x y h => hΘinj (congrArg Subtype.val h), fun w => by
        obtain ⟨z, hz⟩ := hsurj w.1 w.2; exact ⟨z, Subtype.ext hz⟩⟩
  have hψe : ψ = e.toRingHom.comp (algebraMap R (R ⊗[A] Localization.Away a)) := by
    refine RingHom.ext fun x => Subtype.ext ?_
    change ((ψ x : T) : AddMonoidAlgebra K' G) = Θ (x ⊗ₜ 1)
    rw [hψ, hΘt, map_one, ← AddMonoidAlgebra.one_def, mul_one]; rfl
  rw [hψe]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance) (RingHom.Smooth.of_bijective e.bijective)

end

end Desingularization.FunctorialResolution.SmoothLocalHomomorphisms.BaseChangeOfAdjoinedAlgebras
