import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectors
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.RingHom.Smooth
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.DualNumbers
open TensorProduct IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.sq_eq_zero_of_fst_eq_zero {K : Type*} [CommRing K] (y : TrivSqZeroExt K K) (hy : y.fst = 0) : y ^ 2 = 0 := by
  ext
  · simp [pow_two, hy]
  · simp [pow_two, hy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.pow_eq_zero_of_fst_eq_zero {K : Type*} [CommRing K] (y : TrivSqZeroExt K K) (hy : y.fst = 0) {m : ℕ}
    (hm : 2 ≤ m) : y ^ m = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.sq_eq_zero_of_fst_eq_zero y hy, zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.isNilpotent_ker_fstHom {K : Type*} [CommRing K] :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom K K K).toRingHom) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, ← le_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [RingHom.mem_ker] at hx hy
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply] at hx hy
  simp only [Ideal.mem_bot]
  ext
  · simp [hx]
  · simp [hx, hy]

variable {p : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.tangentVectorsExtend_of_formallySmooth_quotient {S₁ S'' : Type u} [CommRing S₁] [CommRing S''] {n : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S₁) (Φ : S₁ →+* S'')
    (E : S'') (φq : (S₁ ⧸ Ideal.span {C.equation p}) →+* (S'' ⧸ Ideal.span {E}))
    (hφq : ∀ s, φq (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Φ s)) (hsm : φq.FormallySmooth)
    (Q : Ideal S'') (hEQ : E ∈ Q) (j : Fin n) (hj : 2 ≤ C.α j) (hjQ : Φ (C.coord j) ∈ Q)
    [Algebra (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')})]
    (hA : ∀ s, algebraMap (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')})
      (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Φ s))
    (Qb : Ideal (S'' ⧸ Ideal.span {((p : ℕ) : S'')})) [Qb.IsPrime]
    (hQb : ∀ s, Ideal.Quotient.mk _ s ∈ Qb ↔ s ∈ Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectorsExtend (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) (Localization.AtPrime Qb) := by
  intro f hf
  let ρB : (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) →+* ResidueField (Localization.AtPrime Qb) :=
    (algebraMap (Localization.AtPrime Qb) _).comp (algebraMap _ (Localization.AtPrime Qb))
  have hρ0 : ∀ b ∈ Qb, ρB b = 0 := by
    intro b hb
    simp only [ρB, RingHom.comp_apply, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Qb) Qb b).2 hb
  have hρu : ∀ b ∉ Qb, IsUnit (ρB b) := by
    intro b hb
    exact (IsLocalization.map_units (Localization.AtPrime Qb) (⟨b, hb⟩ : Qb.primeCompl)).map
      (algebraMap (Localization.AtPrime Qb) (ResidueField (Localization.AtPrime Qb)))
  have hf' : ∀ s, (f (Ideal.Quotient.mk _ s)).fst = ρB (Ideal.Quotient.mk _ (Φ s)) := by
    intro s
    rw [hf, IsScalarTower.algebraMap_apply (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)})
      (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) (Localization.AtPrime Qb), hA]
    rfl
  let f₁ := f.comp (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S₁)}))
  have hf₁ : f₁ (C.equation p) = 0 := by
    have hp : f₁ ((p : ℕ) : S₁) = 0 := by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    have ht : f₁ (C.coord j) ^ C.α j = 0 :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.pow_eq_zero_of_fst_eq_zero _ (by rw [RingHom.comp_apply, hf']; exact hρ0 _ ((hQb _).2 hjQ)) hj
    have hprod : f₁ (∏ i, C.coord i ^ C.α i) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [map_pow, ht])
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, hp, hprod, zero_mul, sub_zero]
  let fD : (S₁ ⧸ Ideal.span {C.equation p}) →+* TrivSqZeroExt (ResidueField (Localization.AtPrime Qb))
      (ResidueField (Localization.AtPrime Qb)) :=
    Ideal.Quotient.lift _ f₁ (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, hf₁, mul_zero])
  have hEb : ρB (Ideal.Quotient.mk _ E) = 0 := hρ0 _ ((hQb E).2 hEQ)
  let ρD : (S'' ⧸ Ideal.span {E}) →+* ResidueField (Localization.AtPrime Qb) :=
    Ideal.Quotient.lift _ (ρB.comp (Ideal.Quotient.mk _)) (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [RingHom.comp_apply, map_mul, map_mul, hEb, mul_zero])
  have hfD : ∀ d, (fD d).fst = ρD (φq d) := by
    intro d
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective d
    simp only [fD, Ideal.Quotient.lift_mk, f₁, RingHom.comp_apply, hf', hφq, ρD]
  letI : Algebra (S₁ ⧸ Ideal.span {C.equation p}) (S'' ⧸ Ideal.span {E}) := φq.toAlgebra
  haveI : Algebra.FormallySmooth (S₁ ⧸ Ideal.span {C.equation p}) (S'' ⧸ Ideal.span {E}) := hsm
  letI : Algebra (S₁ ⧸ Ideal.span {C.equation p}) (TrivSqZeroExt (ResidueField (Localization.AtPrime Qb))
      (ResidueField (Localization.AtPrime Qb))) := fD.toAlgebra
  let I := RingHom.ker (TrivSqZeroExt.fstHom (ResidueField (Localization.AtPrime Qb))
    (ResidueField (Localization.AtPrime Qb)) (ResidueField (Localization.AtPrime Qb))).toRingHom
  let ι : ResidueField (Localization.AtPrime Qb) →+* TrivSqZeroExt (ResidueField (Localization.AtPrime Qb))
      (ResidueField (Localization.AtPrime Qb)) ⧸ I :=
    (Ideal.Quotient.mk I).comp (TrivSqZeroExt.inlHom _ _)
  have hI : ∀ y, Ideal.Quotient.mk I y = ι y.fst := by
    intro y
    change Ideal.Quotient.mk I y = Ideal.Quotient.mk I (TrivSqZeroExt.inl y.fst)
    rw [Ideal.Quotient.eq]
    simp [I, RingHom.mem_ker]
  let g0 : (S'' ⧸ Ideal.span {E}) →ₐ[S₁ ⧸ Ideal.span {C.equation p}] TrivSqZeroExt (ResidueField (Localization.AtPrime Qb))
      (ResidueField (Localization.AtPrime Qb)) ⧸ I :=
    { ι.comp ρD with
      commutes' := fun d => by
        change ι (ρD (φq d)) = Ideal.Quotient.mk I (fD d)
        rw [hI, hfD] }
  let ℓ := Algebra.FormallySmooth.lift I _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.isNilpotent_ker_fstHom g0
  have hℓ : ∀ y, (ℓ y).fst = ρD y := by
    intro y
    have h1 := Algebra.FormallySmooth.mk_lift I _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.isNilpotent_ker_fstHom g0 y
    have h2 : (Ideal.Quotient.mk I) (ℓ y) = Ideal.Quotient.mk I (TrivSqZeroExt.inl (ρD y)) := h1
    rw [Ideal.Quotient.eq] at h2
    simpa [I, RingHom.mem_ker, sub_eq_zero] using h2
  have hℓφ : ∀ d, ℓ (φq d) = fD d := fun d => ℓ.commutes d
  have hpκ : ((p : ℕ) : TrivSqZeroExt (ResidueField (Localization.AtPrime Qb))
      (ResidueField (Localization.AtPrime Qb))) = 0 := by
    have h0 : ((p : ℕ) : ResidueField (Localization.AtPrime Qb)) = 0 := by
      have hB : ((p : ℕ) : S'' ⧸ Ideal.span {((p : ℕ) : S'')}) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S'')})), Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (Set.mem_singleton _)
      rw [← map_natCast ρB, hB, map_zero]
    ext
    · simp [h0]
    · simp
  let gS := ℓ.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {E}))
  let gB : (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) →+* TrivSqZeroExt (ResidueField (Localization.AtPrime Qb))
      (ResidueField (Localization.AtPrime Qb)) :=
    Ideal.Quotient.lift _ gS (fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, map_natCast, hpκ, mul_zero])
  have hgB : ∀ s, gB (Ideal.Quotient.mk _ s) = ℓ (Ideal.Quotient.mk _ s) := fun s => rfl
  have hgBf : ∀ b, (gB b).fst = ρB b := by
    intro b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hgB, hℓ]
    rfl
  let g : Localization.AtPrime Qb →+* TrivSqZeroExt (ResidueField (Localization.AtPrime Qb))
      (ResidueField (Localization.AtPrime Qb)) :=
    IsLocalization.lift (M := Qb.primeCompl) (g := gB) (fun y => by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hgBf]
      exact hρu y y.2)
  have hgl : ∀ b, g (algebraMap _ _ b) = gB b := fun b => IsLocalization.lift_eq _ b
  refine ⟨g, fun x => ?_, fun a => ?_⟩
  · have hc : (TrivSqZeroExt.fstHom (ResidueField (Localization.AtPrime Qb)) (ResidueField (Localization.AtPrime Qb))
        (ResidueField (Localization.AtPrime Qb))).toRingHom.comp g =
        algebraMap (Localization.AtPrime Qb) (ResidueField (Localization.AtPrime Qb)) := by
      refine IsLocalization.ringHom_ext Qb.primeCompl (RingHom.ext fun b => ?_)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, hgl,
        hgBf]
      rfl
    exact RingHom.congr_fun hc x
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [IsScalarTower.algebraMap_apply (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)})
      (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) (Localization.AtPrime Qb), hA, hgl, hgB, ← hφq, hℓφ]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.DualNumbers
