import Mathlib
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

namespace Foliation.Curves.Local.Uniformization

open IsLocalRing TensorProduct

section Lin

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] [IsLocalRing S]

lemma iterate_derivation_mem_maximalIdeal (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) {z : S}
    (hz : z ∈ maximalIdeal S) (n : ℕ) : (⇑V)^[n] z ∈ maximalIdeal S := by
  cases n with
  | zero => simpa using hz
  | succ n => rw [Function.iterate_succ_apply']; exact hV _

lemma mul_derivation_apply_mem_maximalIdeal_sq (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) {x : S}
    (hx : x ∈ maximalIdeal S) (y : S) : x * V y ∈ maximalIdeal S ^ 2 := by
  rw [sq]; exact Ideal.mul_mem_mul hx (hV y)

noncomputable def linearPartOnMaximalIdeal (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) :
    maximalIdeal S →ₗ[S] CotangentSpace S where
  toFun x := (maximalIdeal S).toCotangent ⟨V x, hV x⟩
  map_add' x y := by
    rw [← map_add]; congr 1; ext; simp
  map_smul' s x := by
    rw [RingHom.id_apply, ← map_smul, Ideal.toCotangent_eq]
    simp only [SetLike.val_smul, smul_eq_mul, Derivation.leibniz]
    convert mul_derivation_apply_mem_maximalIdeal_sq V hV x.2 s using 1
    ring

noncomputable def derivationLinearPart (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) :
    Module.End (ResidueField S) (CotangentSpace S) :=
  (Ideal.Cotangent.lift (linearPartOnMaximalIdeal V hV) (fun x y => by
      show (maximalIdeal S).toCotangent _ = 0
      rw [Ideal.toCotangent_eq_zero]
      simp only [MulMemClass.coe_mul, Derivation.leibniz, smul_eq_mul]
      exact add_mem (mul_derivation_apply_mem_maximalIdeal_sq V hV x.2 _) (mul_derivation_apply_mem_maximalIdeal_sq V hV y.2 _))).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

lemma derivationLinearPart_toCotangent (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S)
    (x : maximalIdeal S) :
    derivationLinearPart V hV ((maximalIdeal S).toCotangent x) = (maximalIdeal S).toCotangent ⟨V x, hV x⟩ := rfl

lemma derivationLinearPart_pow_toCotangent (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) (n : ℕ)
    (z : S) (hz : z ∈ maximalIdeal S) :
    (derivationLinearPart V hV ^ n) ((maximalIdeal S).toCotangent ⟨z, hz⟩) =
      (maximalIdeal S).toCotangent ⟨(⇑V)^[n] z, iterate_derivation_mem_maximalIdeal V hV hz n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, derivationLinearPart_toCotangent]
    congr 1
    ext
    simp [Function.iterate_succ_apply']

theorem isNilpotent_derivationLinearPart_iff (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) :
    IsNilpotent (derivationLinearPart V hV) ↔
      ∃ n : ℕ, ∀ z ∈ maximalIdeal S, (⇑V)^[n] z ∈ maximalIdeal S ^ 2 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun z hz => ?_⟩
    have := congrArg (fun f => f ((maximalIdeal S).toCotangent ⟨z, hz⟩)) hn
    simp only [derivationLinearPart_pow_toCotangent, LinearMap.zero_apply] at this
    rwa [Ideal.toCotangent_eq_zero] at this
  · rintro ⟨n, hn⟩
    refine ⟨n, LinearMap.ext fun c => ?_⟩
    obtain ⟨⟨z, hz⟩, rfl⟩ := (maximalIdeal S).toCotangent_surjective c
    rw [derivationLinearPart_pow_toCotangent, LinearMap.zero_apply, Ideal.toCotangent_eq_zero]
    exact hn z hz

theorem isGood_iff_derivationLinearPart (V : Derivation k S S) :
    Statement.RankOne.IsLogCanonical k V ↔
      (∃ s, V s ∉ maximalIdeal S) ∨
        ∃ hV : ∀ s, V s ∈ maximalIdeal S, ¬ IsNilpotent (derivationLinearPart V hV) := by
  by_cases h : ∃ s, V s ∉ maximalIdeal S
  · simp only [Statement.RankOne.IsLogCanonical, h, true_or]
  · have hV : ∀ s, V s ∈ maximalIdeal S := by push Not at h; exact h
    unfold Statement.RankOne.IsLogCanonical
    rw [or_iff_right h, or_iff_right h]
    constructor
    · intro hg
      refine ⟨hV, fun hn => ?_⟩
      obtain ⟨n, hn⟩ := (isNilpotent_derivationLinearPart_iff V hV).mp hn
      obtain ⟨z, hz, hz2⟩ := hg n
      exact hz2 (hn z hz)
    · rintro ⟨hV', hn⟩ n
      by_contra hc
      push Not at hc
      exact hn ((isNilpotent_derivationLinearPart_iff V hV').mpr ⟨n, hc⟩)

theorem derivationLinearPart_smul (V : Derivation k S S) (hV : ∀ s, V s ∈ maximalIdeal S) (e : S)
    (he : ∀ s, (e • V) s ∈ maximalIdeal S) :
    derivationLinearPart (e • V) he = residue S e • derivationLinearPart V hV := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := (maximalIdeal S).toCotangent_surjective c
  rw [LinearMap.smul_apply, derivationLinearPart_toCotangent, derivationLinearPart_toCotangent, ← ResidueField.algebraMap_eq,
    algebraMap_smul, ← map_smul]
  congr 1

theorem isGood_smul_of_isUnit (V : Derivation k S S) (e : S) (he : IsUnit e)
    (h : Statement.RankOne.IsLogCanonical k V) : Statement.RankOne.IsLogCanonical k (e • V) := by
  rw [isGood_iff_derivationLinearPart] at h ⊢
  rcases h with ⟨s, hs⟩ | ⟨hV, hn⟩
  · left
    refine ⟨s, fun h' => hs ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul] at h'
    obtain ⟨u, rfl⟩ := he
    have := Ideal.mul_mem_left _ (↑u⁻¹ : S) h'
    simpa [← mul_assoc] using this
  · have he' : ∀ s, (e • V) s ∈ maximalIdeal S := fun s => by
      rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hV s)
    right
    refine ⟨he', ?_⟩
    rw [derivationLinearPart_smul V hV e he']
    rintro ⟨n, hn'⟩
    apply hn
    refine ⟨n, ?_⟩
    rw [smul_pow] at hn'
    have hc : residue S e ^ n ≠ 0 := pow_ne_zero _ ((residue_ne_zero_iff_isUnit e).mpr he)
    exact (smul_eq_zero.mp hn').resolve_left hc

end Lin

section Nilpotent

theorem isNilpotent_iff_of_linearEquiv_conj {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (e : M ≃ₗ[K] N) (f : Module.End K M) (g : Module.End K N)
    (h : g ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ f) : IsNilpotent g ↔ IsNilpotent f := by
  have hp : ∀ n : ℕ, ∀ x, (g ^ n) (e x) = e ((f ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      exact LinearMap.congr_fun h ((f ^ n) x)
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, LinearMap.ext fun x => e.injective ?_⟩
    rw [← hp, hn]; simp
  · rintro ⟨n, hn⟩
    refine ⟨n, LinearMap.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [hp, hn]; simp

theorem isNilpotent_endBaseChange_iff {K L M : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup M] [Module K M] (f : Module.End K M) :
    IsNilpotent (f.baseChange L) ↔ IsNilpotent f := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← LinearMap.baseChange_pow] at hn
    rw [Module.FaithfullyFlat.zero_iff_lTensor_zero K L]
    refine LinearMap.ext fun x => ?_
    rw [← LinearMap.baseChange_eq_ltensor, hn]
    rfl
  · intro h
    exact h.map (Module.End.baseChangeHom K L M)

end Nilpotent

section BaseChange

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] [IsLocalRing S] [IsLocalRing R]
  [IsLocalHom (algebraMap S R)]

lemma algebraMap_mem_maximalIdeal_of_mem {x : S} (hx : x ∈ maximalIdeal S) : algebraMap S R x ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  exact fun h => hx (isUnit_of_map_unit _ _ h)

lemma mem_maximalIdeal_of_algebraMap_mem {x : S} (hx : algebraMap S R x ∈ maximalIdeal R) :
    x ∈ maximalIdeal S := by
  rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
  exact fun h => hx (h.map _)

lemma residue_smul_cotangentSpace {A : Type*} [CommRing A] [IsLocalRing A] (a : A) (x : CotangentSpace A) :
    residue A a • x = a • x := by
  rw [← ResidueField.algebraMap_eq, algebraMap_smul]

variable (S R) in

noncomputable def cotangentSpaceMap : CotangentSpace S →ₗ[S] CotangentSpace R :=
  Ideal.mapCotangent (maximalIdeal S) (maximalIdeal R) (Algebra.ofId S R)
    (fun _ hx => algebraMap_mem_maximalIdeal_of_mem hx)

lemma cotangentSpaceMap_toCotangent (x : maximalIdeal S) :
    cotangentSpaceMap S R ((maximalIdeal S).toCotangent x) =
      (maximalIdeal R).toCotangent ⟨algebraMap S R x, algebraMap_mem_maximalIdeal_of_mem x.2⟩ := rfl

lemma residue_smul_cotangentSpaceMap_assoc (s : S) (c : ResidueField R) (y : CotangentSpace R) :
    (residue S s • c) • y = c • (s • y) := by
  rw [_root_.Algebra.smul_def, ResidueField.algebraMap_residue, mul_comm, mul_smul, residue_smul_cotangentSpace,
    algebraMap_smul]

variable (S R) in

noncomputable def cotangentBaseChangeAddHom :
    ResidueField R ⊗[ResidueField S] CotangentSpace S →+ CotangentSpace R :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun c => AddMonoidHom.mk' (fun x => c • cotangentSpaceMap S R x)
        (fun x x' => by rw [map_add, _root_.smul_add]))
      (fun c c' => by ext x; simp [_root_.add_smul]))
    (fun a c x => by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [AddMonoidHom.mk'_apply]
      change (residue S s • c) • _ = c • cotangentSpaceMap S R (residue S s • x)
      rw [residue_smul_cotangentSpaceMap_assoc, residue_smul_cotangentSpace, map_smul])

lemma cotangentBaseChangeAddHom_tmul (c : ResidueField R) (x : CotangentSpace S) :
    cotangentBaseChangeAddHom S R (c ⊗ₜ x) = c • cotangentSpaceMap S R x := rfl

lemma cotangentBaseChangeAddHom_smul (c : ResidueField R) (t : ResidueField R ⊗[ResidueField S] CotangentSpace S) :
    cotangentBaseChangeAddHom S R (c • t) = c • cotangentBaseChangeAddHom S R t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [_root_.smul_zero, map_zero, _root_.smul_zero]
  | add a b ha hb => rw [_root_.smul_add, map_add, ha, hb, map_add, _root_.smul_add]
  | tmul c' x =>
    rw [TensorProduct.smul_tmul', cotangentBaseChangeAddHom_tmul, cotangentBaseChangeAddHom_tmul, smul_eq_mul, mul_smul]

variable (S R) in

noncomputable def cotangentBaseChangeMap :
    ResidueField R ⊗[ResidueField S] CotangentSpace S →ₗ[ResidueField R] CotangentSpace R where
  toFun := cotangentBaseChangeAddHom S R
  map_add' := map_add _
  map_smul' := cotangentBaseChangeAddHom_smul

lemma cotangentBaseChangeMap_tmul (c : ResidueField R) (x : CotangentSpace S) :
    cotangentBaseChangeMap S R (c ⊗ₜ x) = c • cotangentSpaceMap S R x := rfl

variable (S R) in

noncomputable def cotangentTensorMap : R ⊗[S] CotangentSpace S →ₗ[R] CotangentSpace R :=
  LinearMap.liftBaseChange R (cotangentSpaceMap S R)

lemma cotangentTensorMap_tmul (r : R) (x : CotangentSpace S) : cotangentTensorMap S R (r ⊗ₜ x) = r • cotangentSpaceMap S R x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

lemma cotangentTensorMap_injective [Module.Flat S R]
    (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R) :
    Function.Injective (cotangentTensorMap S R) := by
  have hsq : ((maximalIdeal S) ^ 2).map (algebraMap S R) = maximalIdeal R ^ 2 := by
    rw [Ideal.map_pow, hm]
  let g : R ⊗[S] CotangentSpace S →ₗ[S] R ⊗[S] (S ⧸ maximalIdeal S ^ 2) :=
    LinearMap.lTensor R (maximalIdeal S).cotangentToQuotientSquare
  have hg : Function.Injective g :=
    Module.Flat.lTensor_preserves_injective_linearMap _
      (Ideal.cotangentToQuotientSquare_injective _)
  let e2 := Algebra.TensorProduct.quotIdealMapEquivTensorQuot R (maximalIdeal S ^ 2)
  let h2 : (R ⧸ maximalIdeal R ^ 2) ≃+* (R ⧸ ((maximalIdeal S) ^ 2).map (algebraMap S R)) :=
    Ideal.quotEquivOfEq hsq.symm
  have key : ∀ u, h2 ((maximalIdeal R).cotangentToQuotientSquare (cotangentTensorMap S R u)) = e2.symm (g u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add]
    | tmul r x =>
      obtain ⟨x, rfl⟩ := (maximalIdeal S).toCotangent_surjective x
      rw [cotangentTensorMap_tmul, cotangentSpaceMap_toCotangent, map_smul, Ideal.toCotangent_to_quotient_square]
      simp only [g, LinearMap.lTensor_tmul, Ideal.toCotangent_to_quotient_square]
      rw [show (Submodule.mkQ (maximalIdeal S ^ 2)) (x : S) = Ideal.Quotient.mk _ (x : S) from rfl,
        Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
        show r • (Submodule.mkQ (maximalIdeal R ^ 2)) (algebraMap S R x) =
          Ideal.Quotient.mk _ (r * algebraMap S R x) from rfl]
      simp only [h2, Ideal.quotEquivOfEq_mk, _root_.Algebra.smul_def, mul_comm]
      rfl
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply hg
  rw [map_zero]
  apply e2.symm.injective
  rw [← key, hu, map_zero, map_zero, map_zero]

noncomputable def tensorToResidueTensor : R ⊗[S] CotangentSpace S →+ ResidueField R ⊗[ResidueField S] CotangentSpace S :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun r => AddMonoidHom.mk' (fun x => residue R r ⊗ₜ x) (tmul_add _))
      (fun r r' => by ext x; simp [add_tmul]))
    (fun s r x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [_root_.Algebra.smul_def, _root_.map_mul, ← ResidueField.algebraMap_residue, ← _root_.Algebra.smul_def,
        TensorProduct.smul_tmul, residue_smul_cotangentSpace])

lemma tensorToResidueTensor_tmul (r : R) (x : CotangentSpace S) : tensorToResidueTensor (r ⊗ₜ x) = residue R r ⊗ₜ x := rfl

lemma cotangentBaseChangeMap_tensorToResidueTensor (u : R ⊗[S] CotangentSpace S) : cotangentBaseChangeMap S R (tensorToResidueTensor u) = cotangentTensorMap S R u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul r x =>
    rw [tensorToResidueTensor_tmul, cotangentBaseChangeMap_tmul, cotangentTensorMap_tmul, residue_smul_cotangentSpace]

lemma tensorToResidueTensor_surjective : Function.Surjective (tensorToResidueTensor (S := S) (R := R)) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u + v, map_add _ _ _⟩
  | tmul c x =>
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨r ⊗ₜ x, rfl⟩

lemma cotangentTensorMap_surjective (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R) :
    Function.Surjective (cotangentTensorMap S R) := by
  intro y
  obtain ⟨⟨w, hw⟩, rfl⟩ := (maximalIdeal R).toCotangent_surjective y
  rw [← hm] at hw
  suffices h : ∀ w (hw' : w ∈ maximalIdeal R),
      w ∈ (maximalIdeal S).map (algebraMap S R) →
        (maximalIdeal R).toCotangent ⟨w, hw'⟩ ∈ LinearMap.range (cotangentTensorMap S R) from
    h w (hm ▸ hw) hw
  intro w hw' hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact ⟨1 ⊗ₜ (maximalIdeal S).toCotangent ⟨x, hx⟩, by rw [cotangentTensorMap_tmul, _root_.one_smul]; rfl⟩
  | zero =>
    convert (LinearMap.range (cotangentTensorMap S R)).zero_mem
    rw [Ideal.toCotangent_eq_zero]; exact Submodule.zero_mem _
  | add a b ha hb iha ihb =>
    have ha' : a ∈ maximalIdeal R := hm ▸ ha
    have hb' : b ∈ maximalIdeal R := hm ▸ hb
    convert (LinearMap.range (cotangentTensorMap S R)).add_mem (iha ha') (ihb hb')
    rw [← map_add]; rfl
  | smul r a ha iha =>
    have ha' : a ∈ maximalIdeal R := hm ▸ ha
    convert (LinearMap.range (cotangentTensorMap S R)).smul_mem r (iha ha')
    rw [← map_smul]; rfl

theorem cotangentBaseChangeMap_bijective [Module.Flat S R]
    (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R) :
    Function.Bijective (cotangentBaseChangeMap S R) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨u, rfl⟩ := tensorToResidueTensor_surjective t
    rw [cotangentBaseChangeMap_tensorToResidueTensor] at ht
    rw [cotangentTensorMap_injective hm (ht.trans (map_zero _).symm), map_zero]
  · intro y
    obtain ⟨u, rfl⟩ := cotangentTensorMap_surjective hm y
    exact ⟨tensorToResidueTensor u, cotangentBaseChangeMap_tensorToResidueTensor u⟩

noncomputable def cotangentBaseChangeEquiv [Module.Flat S R]
    (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R) :
    ResidueField R ⊗[ResidueField S] CotangentSpace S ≃ₗ[ResidueField R] CotangentSpace R :=
  LinearEquiv.ofBijective (cotangentBaseChangeMap S R) (cotangentBaseChangeMap_bijective hm)

variable {k : Type*} [CommRing k] [Algebra k S] [Algebra k R]

lemma derivation_mem_maximalIdeal_of_comp (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s))
    (hV : ∀ r, V r ∈ maximalIdeal R) (s : S) : VS s ∈ maximalIdeal S :=
  mem_maximalIdeal_of_algebraMap_mem (by rw [← hcomp]; exact hV _)

theorem derivationLinearPart_comp_cotangentBaseChangeMap (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s))
    (hV : ∀ r, V r ∈ maximalIdeal R) (hVS : ∀ s, VS s ∈ maximalIdeal S) :
    derivationLinearPart V hV ∘ₗ cotangentBaseChangeMap S R =
      cotangentBaseChangeMap S R ∘ₗ (derivationLinearPart VS hVS).baseChange (ResidueField R) := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c x =>
    obtain ⟨x, rfl⟩ := (maximalIdeal S).toCotangent_surjective x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, cotangentBaseChangeMap_tmul,
      cotangentBaseChangeMap_tmul, map_smul, cotangentSpaceMap_toCotangent, derivationLinearPart_toCotangent, derivationLinearPart_toCotangent,
      cotangentSpaceMap_toCotangent]
    congr 2
    exact Subtype.ext (hcomp x)

theorem isNilpotent_derivationLinearPart_iff_of_flat [Module.Flat S R]
    (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R)
    (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s))
    (hV : ∀ r, V r ∈ maximalIdeal R) (hVS : ∀ s, VS s ∈ maximalIdeal S) :
    IsNilpotent (derivationLinearPart V hV) ↔ IsNilpotent (derivationLinearPart VS hVS) := by
  rw [isNilpotent_iff_of_linearEquiv_conj (cotangentBaseChangeEquiv hm) _ (derivationLinearPart V hV)
    (derivationLinearPart_comp_cotangentBaseChangeMap V VS hcomp hV hVS), isNilpotent_endBaseChange_iff]

theorem derivation_mapsTo_maximalIdeal_iff_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s))
    (y : ι → S) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (algebraMap S R (y j)) = if i = j then 1 else 0)
    (c : ι → R) (V' : Derivation k R R) (hV' : ∀ r, V' r ∈ maximalIdeal R)
    (hdec : V = ∑ i, c i • D i + V') :
    (∀ r, V r ∈ maximalIdeal R) ↔ ∀ s, VS s ∈ maximalIdeal S := by
  have happ : ∀ r, V r = ∑ i, c i * D i r + V' r := by
    intro r
    have := congrFun (congrArg Derivation.coeFnAddMonoidHom hdec) r
    simp only [map_add, map_sum, Derivation.coeFnAddMonoidHom_apply, Pi.add_apply,
      Finset.sum_apply, Derivation.smul_apply, smul_eq_mul] at this
    exact this
  constructor
  · exact fun hV s => derivation_mem_maximalIdeal_of_comp V VS hcomp hV s
  · intro hVS r
    have hc : ∀ j, c j ∈ maximalIdeal R := by
      intro j
      have h1 := happ (algebraMap S R (y j))
      simp only [hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at h1
      have h2 : c j = V (algebraMap S R (y j)) - V' (algebraMap S R (y j)) := by
        rw [h1]; ring
      rw [h2, hcomp]
      exact sub_mem (algebraMap_mem_maximalIdeal_of_mem (hVS _)) (hV' _)
    rw [happ]
    exact add_mem (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hc i)) (hV' r)

theorem isGood_iff_of_flat [Module.Flat S R]
    (hm : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Derivation k R R) (VS : Derivation k S S)
    (hcomp : ∀ s, V (algebraMap S R s) = algebraMap S R (VS s))
    (y : ι → S) (D : ι → Derivation k R R)
    (hD : ∀ i j, D i (algebraMap S R (y j)) = if i = j then 1 else 0)
    (c : ι → R) (V' : Derivation k R R) (hV' : ∀ r, V' r ∈ maximalIdeal R)
    (hdec : V = ∑ i, c i • D i + V') :
    Statement.RankOne.IsLogCanonical k VS ↔ Statement.RankOne.IsLogCanonical k V := by
  have hiff := derivation_mapsTo_maximalIdeal_iff_of_basis V VS hcomp y D hD c V' hV' hdec
  rw [isGood_iff_derivationLinearPart, isGood_iff_derivationLinearPart]
  by_cases hV : ∀ r, V r ∈ maximalIdeal R
  · have hVS := hiff.mp hV
    have n1 : ¬ ∃ s, VS s ∉ maximalIdeal S := fun ⟨s, hs⟩ => hs (hVS s)
    have n2 : ¬ ∃ r, V r ∉ maximalIdeal R := fun ⟨r, hr⟩ => hr (hV r)
    rw [or_iff_right n1, or_iff_right n2]
    exact ⟨fun ⟨_, h⟩ => ⟨hV, by rwa [isNilpotent_derivationLinearPart_iff_of_flat hm V VS hcomp hV hVS]⟩,
      fun ⟨_, h⟩ => ⟨hVS, by rwa [← isNilpotent_derivationLinearPart_iff_of_flat hm V VS hcomp hV hVS]⟩⟩
  · have hVS : ¬ ∀ s, VS s ∈ maximalIdeal S := fun h => hV (hiff.mpr h)
    push Not at hV hVS
    exact ⟨fun _ => Or.inl hV, fun _ => Or.inl hVS⟩

example : (maximalIdeal ℚ).map (algebraMap ℚ ℚ) = maximalIdeal ℚ ∧ Module.Flat ℚ ℚ :=
  ⟨Ideal.map_id _, inferInstance⟩

end BaseChange

end Foliation.Curves.Local.Uniformization
