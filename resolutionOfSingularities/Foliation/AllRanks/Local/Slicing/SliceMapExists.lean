import Foliation.AllRanks.Local.Slicing.SliceTheorem
import Foliation.AllRanks.Local.Slicing.LocalIndEtaleOverBase
import Foliation.AllRanks.Local.Slicing.SliceEquationLemmas

universe u

namespace Foliation.AllRanks.Local.Slicing

open TensorProduct IsLocalRing Statement.RationalCharts Slicing

open TensorProduct

theorem isIntegral_image_of_etale {A E' K L : Type*} [CommRing A] [CommRing E'] [Algebra A E'] [Algebra.Etale A E']
    [Field K] [Field L] [Algebra K L] (g : A →+* K) (φ : E' →+* L)
    (hc : ∀ a, algebraMap K L (g a) = φ (algebraMap A E' a)) (e : E') : IsIntegral K (φ e) := by
  letI : Algebra A K := g.toAlgebra
  letI : Algebra A L := ((algebraMap K L).comp g).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  let φA : E' →ₐ[A] L := { φ with commutes' := fun a => (hc a).symm }
  let ψ : K ⊗[A] E' →ₐ[K] L := Algebra.TensorProduct.lift (Algebra.ofId K L) φA (fun _ _ => Commute.all _ _)
  haveI : Algebra.Etale K (K ⊗[A] E') := inferInstance
  haveI : Module.Finite K (K ⊗[A] E') := Algebra.FormallyUnramified.finite_of_free K _
  have h1 : IsIntegral K ((1 : K) ⊗ₜ[A] e) := Algebra.IsIntegral.isIntegral _
  have h2 : ψ ((1 : K) ⊗ₜ[A] e) = φ e := by simp [ψ, φA]
  rw [← h2]; exact h1.map ψ

theorem exists_integral_div_of_localIndEtale {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]
    (h : Algebra.LocalIndEtale S T) {K L : Type*} [Field K] [Field L] [Algebra K L]
    (g : S →+* K) (f : T →+* L) (hc : ∀ s, algebraMap K L (g s) = f (algebraMap S T s)) (t : T) :
    ∃ a b : L, IsIntegral K a ∧ IsIntegral K b ∧ b ≠ 0 ∧ f t = a / b := by
  obtain ⟨-, ι, Rα, -, hcov, hess⟩ := h
  obtain ⟨i, hi⟩ := hcov t
  obtain ⟨-, E', _, _, het, q, hq, ⟨eqv⟩⟩ := hess i
  let y := eqv.symm ⟨t, hi⟩
  obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective q.primeCompl y
  let φ : E' →+* L := f.comp ((Rα i).val.toRingHom.comp (eqv.toRingHom.comp (algebraMap E' (Localization.AtPrime q))))
  have hcφ : ∀ s, algebraMap K L (g s) = φ (algebraMap S E' s) := by
    intro s
    rw [hc]
    simp only [φ, RingHom.comp_apply]
    congr 1
    rw [← IsScalarTower.algebraMap_apply]
    simp
  have hs : IsUnit (algebraMap E' (Localization.AtPrime q) s) := IsLocalization.map_units _ s
  have hφs : φ s ≠ 0 := by
    have := (hs.map (f.comp ((Rα i).val.toRingHom.comp eqv.toRingHom)))
    exact this.ne_zero
  have key : φ a = f t * φ s := by
    have h2 : y * algebraMap E' (Localization.AtPrime q) s = algebraMap E' (Localization.AtPrime q) a := by
      rw [← hy]; exact IsLocalization.mk'_spec _ _ _
    have h3 := congrArg (fun z => f ((Rα i).val (eqv z))) h2
    simp only [_root_.map_mul] at h3
    show f ((Rα i).val (eqv _)) = f t * f ((Rα i).val (eqv _))
    rw [← h3]
    simp [y]
  refine ⟨φ a, φ s, isIntegral_image_of_etale g φ hcφ a, isIntegral_image_of_etale g φ hcφ s, hφs, ?_⟩
  rw [key, mul_div_cancel_right₀ _ hφs]

section Quot

theorem exists_isAlgClosed_of_isPrime_ker {k A : Type u} [Field k] [CommRing A] [Algebra k A] (I : Ideal A) [I.IsPrime] :
    ∃ (EH : Type u) (_ : Field EH) (_ : Algebra k EH) (j : A →ₐ[k] EH), IsAlgClosed EH ∧ (∀ z, j z = 0 ↔ z ∈ I) ∧
      ∀ (K : Type u) [Field K] [Algebra K EH], (∀ z, j z ∈ (algebraMap K EH).range) → Algebra.IsAlgebraic K EH := by
  classical
  let Q := A ⧸ I
  let Fr := FractionRing Q
  let EH := AlgebraicClosure Fr
  let j : A →ₐ[k] EH := (IsScalarTower.toAlgHom k Fr EH).comp
    ((IsScalarTower.toAlgHom k Q Fr).comp (Ideal.Quotient.mkₐ k I))
  have hj : ∀ z, j z = algebraMap Fr EH (algebraMap Q Fr (Ideal.Quotient.mk I z)) := fun z => rfl
  refine ⟨EH, inferInstance, inferInstance, j, inferInstance, fun z => ?_, fun K _ _ hK => ?_⟩
  · rw [hj, map_eq_zero_iff _ (algebraMap Fr EH).injective,
      map_eq_zero_iff _ (IsFractionRing.injective Q Fr), Ideal.Quotient.eq_zero_iff_mem]
  · have hFr : ∀ x : Fr, algebraMap Fr EH x ∈ (algebraMap K EH).fieldRange := fun x => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q) x
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [map_div₀]
      have h1 : ∀ z, j z ∈ (algebraMap K EH).fieldRange := fun z => by
        obtain ⟨y, hy⟩ := hK z; exact ⟨y, hy⟩
      exact div_mem (h1 a') (h1 b')
    have hinj : Function.Injective (algebraMap K EH).rangeRestrict := fun a b h =>
      (algebraMap K EH).injective (congrArg Subtype.val h)
    let e := RingEquiv.ofBijective (algebraMap K EH).rangeRestrict ⟨hinj, RingHom.rangeRestrict_surjective _⟩
    have hFr' : ∀ x : Fr, algebraMap Fr EH x ∈ (algebraMap K EH).range := fun x => by
      obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 (hFr x)
      exact ⟨y, hy⟩
    let ψ : Fr →+* K := e.symm.toRingHom.comp ((algebraMap Fr EH).codRestrict (algebraMap K EH).range hFr')
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Fr) x)
    refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have he : (algebraMap K EH).comp ψ = algebraMap Fr EH := by
      ext y
      have := e.apply_symm_apply ⟨algebraMap Fr EH y, hFr' y⟩
      exact congrArg Subtype.val this
    rw [he]; exact hpx

end Quot

section Slice

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)

theorem isIntegral_sliceField_sliceMapExtendByZero_of_mem_scaledBoundaryNormalization {n ρ : ℕ} (hP : P.IsAdmissible n ρ) {o : E} (ho : o ∈ scaledBoundaryNormalization P.chart P.boundaryScale) :
    IsIntegral (P.sliceField jH) (P.sliceMapExtendByZero jH o) := by
  have hi : IsIntegral (chartIntersectBase P.chart) o := ho.1
  have hoR : o ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP ho
  obtain ⟨p, hpm, hp⟩ := hi
  have hle : chartIntersectBase P.chart ≤ P.chart.R := inf_le_left
  let f : chartIntersectBase P.chart →+* EH := jH.toRingHom.comp (Subalgebra.inclusion hle).toRingHom
  have hf : ∀ z, f z ∈ P.sliceField jH := fun z => by
    have := sliceMapExtendByZero_mem_sliceField_of_mem_chartIntersectBase P jH z.2
    rwa [sliceMapExtendByZero_apply_of_mem_R P jH (hle z.2)] at this
  let ψ : chartIntersectBase P.chart →+* P.sliceField jH := f.codRestrict (P.sliceField jH) hf
  refine ⟨p.map ψ, hpm.map ψ, ?_⟩
  rw [Polynomial.eval₂_map]
  have e1 : (algebraMap (P.sliceField jH) EH).comp ψ = jH.toRingHom.comp (Subalgebra.inclusion hle).toRingHom := rfl
  rw [e1, sliceMapExtendByZero_apply_of_mem_R P jH hoR]
  have e2 : jH ⟨o, hoR⟩ = jH.toRingHom ⟨o, hoR⟩ := rfl
  rw [e2, ← Polynomial.hom_eval₂]
  have h0 : p.eval₂ (Subalgebra.inclusion hle).toRingHom (⟨o, hoR⟩ : P.chart.R) = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p (Subalgebra.inclusion hle).toRingHom P.chart.R.val.toRingHom ⟨o, hoR⟩
    rw [ZeroMemClass.coe_zero]
    refine this.trans ?_
    exact hp
  rw [h0, map_zero]

theorem exists_isSliceMap {n ρ : ℕ} (hP : P.IsAdmissible n ρ) :
    ∃ (EH : Type u) (_ : Field EH) (_ : Algebra k EH) (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH := by
  classical
  have hH : IsHenselizationAtOrigin P.chart.κ P.chart.R P.chart.vars := hP.1.isOfRationalType.1.isHenselizationAtOrigin
  haveI hreg : IsRegularLocalRing P.chart.R := chartRing_isRegularLocalRing P.chart hH
  let ut' : P.chart.R := ⟨P.sliceElement, ut_mem_R P hP⟩
  obtain ⟨w, hwU, hw⟩ := hP.2.2.2.2.2.2.2.1
  let w' : P.chart.R := ⟨w, hwU.1⟩
  have hwu : IsUnit w' := ⟨⟨w', ⟨w⁻¹, hwU.2.2⟩, Subtype.ext (by
    show w * w⁻¹ = 1
    exact mul_inv_cancel₀ hwU.2.1), Subtype.ext (by
    show w⁻¹ * w = 1
    exact inv_mul_cancel₀ hwU.2.1)⟩, rfl⟩
  have hut : ut' = w' * P.chart.u P.sliceCoordinate := Subtype.ext (by show P.sliceCoefficient * _ = w * _; exact hw)
  have hu0 : P.chart.u P.sliceCoordinate ∈ maximalIdeal P.chart.R := by
    obtain ⟨-, hHL, hy, -⟩ := hH
    exact hy (.inr (.inr P.sliceCoordinate))
  have hm : ut' ∈ maximalIdeal P.chart.R := by rw [hut]; exact Ideal.mul_mem_left _ _ hu0
  have hsq : ut' ∉ maximalIdeal P.chart.R ^ 2 := by
    intro h
    apply u_not_mem_span_bdy_sup_maximalIdeal_sq P.chart hH P.sliceCoordinate
    apply Ideal.mem_sup_right
    have e : P.chart.u P.sliceCoordinate = ((hwu.unit⁻¹ : (P.chart.R)ˣ) : P.chart.R) * ut' := by
      rw [hut, ← mul_assoc]; simp
    rw [e]; exact Ideal.mul_mem_left _ _ h
  have hprime : (Ideal.span ({ut'} : Set P.chart.R)).IsPrime := by
    haveI hQreg := IsRegularLocalRing.quotient_span_singleton hm hsq
    haveI : IsDomain (P.chart.R ⧸ Ideal.span ({ut'} : Set P.chart.R)) := IsRegularLocalRing.isDomain _
    exact (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
  obtain ⟨EH, _, _, j, hac, hker, halg⟩ := exists_isAlgClosed_of_isPrime_ker (k := k) (Ideal.span ({ut'} : Set P.chart.R))
  refine ⟨EH, inferInstance, inferInstance, j, hac, ?_, ?_⟩
  · intro z
    rw [hker, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, by show (a : E) * P.sliceElement = P.sliceElement * a; ring⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨⟨v, hv⟩, Subtype.ext (by show v * P.sliceElement = (z : E); rw [h]; ring)⟩
  · let Kc := algebraicClosure (P.sliceField j) EH
    have hint : ∀ x : EH, IsIntegral Kc x → x ∈ Kc := fun x hx =>
      mem_algebraicClosure_iff.2 (isIntegral_trans (R := P.sliceField j) (A := Kc) x hx).isAlgebraic
    obtain ⟨hle, hloc⟩ := hP.2.2.2.1.2.2.1
    letI : Algebra (scaledBoundaryNormalization P.chart P.boundaryScale) P.chart.R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    let f0 : scaledBoundaryNormalization P.chart P.boundaryScale →+* EH := j.toRingHom.comp (Subalgebra.inclusion hle).toRingHom
    have hf0 : ∀ o, f0 o ∈ Kc := fun o => by
      apply hint
      have h1 := isIntegral_sliceField_sliceMapExtendByZero_of_mem_scaledBoundaryNormalization P j hP o.2
      rw [sliceMapExtendByZero_apply_of_mem_R P j (hle o.2)] at h1
      exact h1.tower_top
    let g : scaledBoundaryNormalization P.chart P.boundaryScale →+* Kc := f0.codRestrict Kc hf0
    have hR : ∀ z : P.chart.R, j z ∈ (algebraMap Kc EH).range := fun z => by
      obtain ⟨a, b, ha, hb, hb0, he⟩ :=
        exists_integral_div_of_localIndEtale hloc g j.toRingHom (fun s => rfl) z
      have hm : j z ∈ Kc := by
        show j.toRingHom z ∈ Kc
        rw [he]; exact div_mem (hint a ha) (hint b hb)
      exact ⟨⟨j z, hm⟩, rfl⟩
    haveI := halg Kc hR
    refine ⟨fun x => ?_⟩
    exact (isIntegral_trans (R := P.sliceField j) (A := Kc) x
      (Algebra.IsAlgebraic.isAlgebraic (R := Kc) x).isIntegral).isAlgebraic

end Slice

end Foliation.AllRanks.Local.Slicing
