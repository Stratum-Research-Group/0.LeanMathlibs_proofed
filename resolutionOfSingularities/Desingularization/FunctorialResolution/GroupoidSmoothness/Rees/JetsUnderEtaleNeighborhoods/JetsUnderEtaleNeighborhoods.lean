import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJets.AdaptedJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EtaleFrobeniusLift
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.BireesAlgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusPowerLifts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

lemma quotient_mk_lift {A : Type u} [CommRing A] (I : Ideal A) (x : A ⧸ I) : Ideal.Quotient.mk I (quotientLift I x) = x := by
  show Ideal.Quotient.mk I (Function.surjInv Ideal.Quotient.mk_surjective x) = x
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective x

section

variable {k : Type u} [Field k] {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [CommRing B'] [CommRing KB']
  [Algebra k B] [Algebra k B'] [Algebra B KB] [Algebra B' KB'] [Algebra B B']
  (φK : KB →+* KB') (hφK : φK.comp (algebraMap B KB) = (algebraMap B' KB').comp (algebraMap B B'))

include hφK in
lemma fractionMap_smul (b : B) (x : KB) : φK (b • x) = algebraMap B B' b • φK x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  exact RingHom.congr_fun hφK b

include hφK in
lemma map_mem_smul_of_le (N : Submodule B KB) (N' : Submodule B' KB') (hN : ∀ x ∈ N, φK x ∈ N') (I : Ideal B)
    (I' : Ideal B') (hI : I.map (algebraMap B B') ≤ I') {x : KB} (hx : x ∈ I • N) : φK x ∈ I' • N' := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha n hn
    rw [fractionMap_smul φK hφK]
    exact Submodule.smul_mem_smul (hI (Ideal.mem_map_of_mem _ ha)) (hN n hn)
  · intro y z hy hz
    rw [map_add]
    exact add_mem hy hz

variable (Q : BigradedData B KB) (Q' : BigradedData B' KB') (hIS : Q.baseIdeal.map (algebraMap B B') ≤ Q'.baseIdeal) (q m : ℕ)
  (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] B ⧸ Q.baseIdeal ^ m) (κ' : powerSubalgebra k Q'.baseIdeal q →ₐ[k] B' ⧸ Q'.baseIdeal ^ m)
  (ψ : powerSubalgebra k Q.baseIdeal q ≃+* powerSubalgebra k Q'.baseIdeal q)
  (hκ : ∀ c, κ' (ψ c) = Ideal.Quotient.mk _ (algebraMap B B' (quotientLift _ (κ c))))
  (hM : ∀ ν, ∀ x ∈ Q.piece ν, φK x ∈ Q'.piece ν)

include hκ in
lemma lift_residue_swap_mem (c : powerSubalgebra k Q.baseIdeal q) :
    algebraMap B B' (quotientLift _ (κ c)) - quotientLift _ (κ' (ψ c)) ∈ Q'.baseIdeal ^ m := by
  rw [← Ideal.Quotient.eq, quotient_mk_lift, hκ]

include hκ hM in
lemma sum_lift_residue_swap_mem {ι : Type*} [Fintype ι] (ν : ℕ × ℕ) (c : ι → powerSubalgebra k Q.baseIdeal q) (v : ι → KB) (hv : ∀ i, v i ∈ Q.piece ν) :
    ∑ i, algebraMap B B' (quotientLift _ (κ (c i))) • φK (v i) - ∑ i, quotientLift _ (κ' (ψ (c i))) • φK (v i) ∈
      Q'.baseIdeal ^ m • Q'.piece ν := by
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← sub_smul]
  exact Submodule.smul_mem_smul (lift_residue_swap_mem Q Q' q m κ κ' ψ hκ (c i)) (hM ν (v i) (hv i))

include hφK in
lemma fractionMap_sub_sum {ι : Type*} [Fintype ι] (x : KB) (a : ι → B) (v : ι → KB) :
    φK (x - ∑ i, a i • v i) = φK x - ∑ i, algebraMap B B' (a i) • φK (v i) := by
  simp only [map_sub, map_sum, fractionMap_smul φK hφK]

include hφK hIS hκ hM in
lemma map_expansion_sub_mem {ι : Type*} [Fintype ι] {ν : ℕ × ℕ} {x : KB} (c : ι → powerSubalgebra k Q.baseIdeal q) (v : ι → KB)
    (hv : ∀ i, v i ∈ Q.piece ν) (h : x - ∑ i, quotientLift _ (κ (c i)) • v i ∈ Q.baseIdeal ^ m • Q.piece ν) :
    φK x - ∑ i, quotientLift _ (κ' (ψ (c i))) • φK (v i) ∈ Q'.baseIdeal ^ m • Q'.piece ν := by
  have hI : (Q.baseIdeal ^ m).map (algebraMap B B') ≤ Q'.baseIdeal ^ m := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hIS m
  have h1 := map_mem_smul_of_le φK hφK (Q.piece ν) (Q'.piece ν) (hM ν) _ _ hI h
  have h2 := sum_lift_residue_swap_mem φK Q Q' q m κ κ' ψ hκ hM ν c v hv
  rw [fractionMap_sub_sum φK hφK] at h1
  have := add_mem h1 h2
  rwa [sub_add_sub_cancel] at this

include hφK hIS hκ hM in
lemma expansion_of_mapped_expansion {ι : Type*} [Fintype ι] {ν : ℕ × ℕ} {x : KB} {x' : KB'} (hx : x ∈ Q.piece ν)
    (hinj : ∀ x ∈ Q.piece ν, φK x ∈ Q'.baseIdeal ^ m • Q'.piece ν → x ∈ Q.baseIdeal ^ m • Q.piece ν)
    (hxx : x' - φK x ∈ Q'.baseIdeal ^ m • Q'.piece ν) (c' : ι → powerSubalgebra k Q'.baseIdeal q) (v : ι → KB) (hv : ∀ i, v i ∈ Q.piece ν)
    (hc' : x' - ∑ i, quotientLift _ (κ' (c' i)) • φK (v i) ∈ Q'.baseIdeal ^ m • Q'.piece ν) :
    x - ∑ i, quotientLift _ (κ (ψ.symm (c' i))) • v i ∈ Q.baseIdeal ^ m • Q.piece ν := by
  apply hinj
  · exact sub_mem hx (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i))
  · rw [fractionMap_sub_sum φK hφK]
    have h2 := sum_lift_residue_swap_mem φK Q Q' q m κ κ' ψ hκ hM ν (fun i => ψ.symm (c' i)) v hv
    simp only [RingEquiv.apply_symm_apply] at h2
    have h3 := sub_mem (sub_mem hc' hxx) h2
    convert h3 using 1
    abel

include hφK hIS hκ hM in
theorem isJetOf_transport
    (hspan : ∀ ν, ∀ x' ∈ Q'.piece ν, ∃ x ∈ Q.piece ν, x' - φK x ∈ Q'.baseIdeal ^ m • Q'.piece ν)
    (hinj : ∀ ν, ∀ x ∈ Q.piece ν, φK x ∈ Q'.baseIdeal ^ m • Q'.piece ν → x ∈ Q.baseIdeal ^ m • Q.piece ν)
    (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → KB) (hJ : Q.IsJetBasis q m κ J w) :
    Q'.IsJetBasis q m κ' (J.map ψ.toRingHom) (fun i : Fin J.rank => φK (w i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hJ
  have hw : ∀ (ν : ℕ × ℕ) (i : {i // J.degree i = ν}), w i.1 ∈ Q.piece ν := by
    rintro ν ⟨i, rfl⟩
    exact h1 i
  refine ⟨fun i => hM _ _ (h1 i), ?_, ?_, ?_, ?_⟩
  · intro ν hν x' hx'
    obtain ⟨x, hx, hxx⟩ := hspan ν x' hx'
    obtain ⟨c, hc, huniq⟩ := h2 ν hν x hx
    refine ⟨fun i => ψ (c i), ?_, ?_⟩
    · have h6 : φK x - ∑ i : {i // J.degree i = ν}, quotientLift _ (κ' (ψ (c i))) • φK (w i.1) ∈
          Q'.baseIdeal ^ m • Q'.piece ν :=
        map_expansion_sub_mem φK hφK Q Q' hIS q m κ κ' ψ hκ hM (ι := {i // J.degree i = ν}) (ν := ν) (x := x) c (fun i => w i.1) (hw ν) hc
      have h7 := add_mem hxx h6
      rw [sub_add_sub_cancel] at h7
      exact h7
    · intro c' hc'
      have h6 : x - ∑ i : {i // J.degree i = ν}, quotientLift _ (κ (ψ.symm (c' i))) • w i.1 ∈
          Q.baseIdeal ^ m • Q.piece ν :=
        expansion_of_mapped_expansion φK hφK Q Q' hIS q m κ κ' ψ hκ hM hx (hinj ν) hxx c'
          (fun i => w i.1) (hw ν) hc'
      have e := huniq _ h6
      funext i
      rw [← e]
      exact (ψ.apply_symm_apply (c' i)).symm
  · intro i j hij
    have h6 : φK (w i * w j) - ∑ l : {l // J.degree l = J.degree i + J.degree j},
        quotientLift _ (κ' (ψ (J.mulCoeff i j l.1))) • φK (w l.1) ∈
          Q'.baseIdeal ^ m • Q'.piece (J.degree i + J.degree j) :=
      map_expansion_sub_mem φK hφK Q Q' hIS q m κ κ' ψ hκ hM
        (ι := {l // J.degree l = J.degree i + J.degree j}) (ν := J.degree i + J.degree j) (x := w i * w j) (fun l => J.mulCoeff i j l.1) (fun l => w l.1) (hw _) (h3 i j hij)
    rw [map_mul] at h6
    exact h6
  · have h6 : φK 1 - ∑ l : {l // J.degree l = 0}, quotientLift _ (κ' (ψ (J.unitCoeff l.1))) • φK (w l.1) ∈
        Q'.baseIdeal ^ m • Q'.piece 0 :=
      map_expansion_sub_mem φK hφK Q Q' hIS q m κ κ' ψ hκ hM
        (ι := {l // J.degree l = 0}) (ν := 0) (x := 1) (fun l => J.unitCoeff l.1) (fun l => w l.1) (hw _) h4
    rw [map_one] at h6
    exact h6
  · intro i n n' hi
    have h6 : φK (w i) - ∑ l : {l // J.degree l = (n + 1, n')},
        quotientLift _ (κ' (ψ (J.levelMap i l.1))) • φK (w l.1) ∈
          Q'.baseIdeal ^ m • Q'.piece (n + 1, n') :=
      map_expansion_sub_mem φK hφK Q Q' hIS q m κ κ' ψ hκ hM
        (ι := {l // J.degree l = (n + 1, n')}) (ν := (n + 1, n')) (x := w i) (fun l => J.levelMap i l.1) (fun l => w l.1) (hw _) (h5 i n n' hi)
    exact h6

end

section

open scoped TensorProduct

theorem isReduced_of_etale {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] [IsReduced A]
    [IsNoetherianRing A] [Algebra.Etale A A'] : IsReduced A' := by
  classical
  let ι := {P : Ideal A // P ∈ minimalPrimes A}
  haveI : Fintype ι := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  haveI hprime : ∀ i : ι, i.1.IsPrime := fun i => i.2.1.1
  let Kf : ι → Type u := fun i => FractionRing (A ⧸ i.1)
  let f : A →ₗ[A] ((i : ι) → Kf i) := LinearMap.pi (fun i => Algebra.linearMap A (Kf i))
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have hmem : a ∈ sInf (minimalPrimes A) := by
      rw [Ideal.mem_sInf]
      intro P hP
      have h1 := congr_fun ha ⟨P, hP⟩
      simp only [f, LinearMap.pi_apply, Algebra.linearMap_apply, Pi.zero_apply] at h1
      rw [IsScalarTower.algebraMap_apply A (A ⧸ P) (FractionRing (A ⧸ P))] at h1
      have h2 := (IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P))) (h1.trans (map_zero _).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hmem
    obtain ⟨n, hn⟩ := hmem
    exact IsReduced.eq_zero a ⟨n, by simpa using hn⟩
  have hrt := Module.Flat.rTensor_preserves_injective_linearMap (M := A') f hf
  refine ⟨fun x hx => ?_⟩
  have hi : ∀ i : ι, ((1 : Kf i) ⊗ₜ[A] x : Kf i ⊗[A] A') = 0 := by
    intro i
    haveI : IsReduced (Kf i ⊗[A] A') := Algebra.FormallyUnramified.isReduced_of_field (Kf i) _
    apply IsReduced.eq_zero
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, one_pow, hn, TensorProduct.tmul_zero]
  have h0 : LinearMap.rTensor A' f ((1 : A) ⊗ₜ[A] x) = 0 := by
    apply (TensorProduct.piLeft A A' Kf).injective
    rw [LinearMap.rTensor_tmul, (TensorProduct.piLeft A A' Kf).map_zero]
    funext i
    simpa [f] using hi i
  have h1 : ((1 : A) ⊗ₜ[A] x : A ⊗[A] A') = 0 := hrt (h0.trans (map_zero _).symm)
  have := congrArg (TensorProduct.lid A A') h1
  simpa using this

end

section

open scoped TensorProduct in
private lemma elem_mul_eq_elem_mul_one_tmul {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] (z : S ⊗[R] S) :
    Algebra.FormallyUnramified.elem R S * z =
      Algebra.FormallyUnramified.elem R S * ((1 : S) ⊗ₜ[R] (Algebra.TensorProduct.lmul' R z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 : (a ⊗ₜ[R] b : S ⊗[R] S) = (a ⊗ₜ[R] (1 : S)) * ((1 : S) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h2 : ((1 : S) ⊗ₜ[R] (a * b) : S ⊗[R] S) = ((1 : S) ⊗ₜ[R] a) * ((1 : S) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [Algebra.TensorProduct.lmul'_apply_tmul, h1, h2, ← mul_assoc, ← mul_assoc, mul_comm _ (a ⊗ₜ[R] (1 : S)),
      mul_comm _ ((1 : S) ⊗ₜ[R] a), Algebra.FormallyUnramified.one_tmul_mul_elem]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, TensorProduct.tmul_add, mul_add]

open scoped TensorProduct in
private theorem exists_etale_retraction_neighborhood_aux (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (IS : Ideal A) (d : ℕ)
    (t : Fin d → A)
    (hEt : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) :
      MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.Etale) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra k A') (_ : IsScalarTower k A A'),
      Algebra.Etale A A' ∧ ∃ (μ : A' →+* A ⧸ IS) (r : A ⧸ IS →ₐ[k] A'),
        (∀ a, μ (algebraMap A A' a) = Ideal.Quotient.mk IS a) ∧
        RingHom.ker μ = IS.map (algebraMap A A') ∧ (∀ y, μ (r y) = y) := by
  classical
  letI iSA : Algebra (MvPolynomial (Fin d) k) A := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have hSA : ∀ x, algebraMap (MvPolynomial (Fin d) k) A x = MvPolynomial.aeval t x := fun _ => rfl
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) (A ⧸ IS) := by
    rw [← RingHom.etale_algebraMap]
    convert hEt using 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) k) A (A ⧸ IS), IsScalarTower.algebraMap_apply k A (A ⧸ IS),
        hSA, MvPolynomial.aeval_C]
    · intro i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
      rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) k) A (A ⧸ IS), hSA, MvPolynomial.aeval_X,
        Ideal.Quotient.algebraMap_eq]
  let π : A ⊗[MvPolynomial (Fin d) k] (A ⧸ IS) →ₐ[MvPolynomial (Fin d) k]
      (A ⧸ IS) ⊗[MvPolynomial (Fin d) k] (A ⧸ IS) :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ _ IS) (AlgHom.id _ _)
  have hπ : Function.Surjective π :=
    Algebra.TensorProduct.map_surjective _ _ (Ideal.Quotient.mkₐ_surjective _ IS) Function.surjective_id
  obtain ⟨f, hf⟩ := hπ (Algebra.FormallyUnramified.elem (MvPolynomial (Fin d) k) (A ⧸ IS))
  let μT : A ⊗[MvPolynomial (Fin d) k] (A ⧸ IS) →+* A ⧸ IS :=
    ((Algebra.TensorProduct.lmul' (MvPolynomial (Fin d) k)).comp π).toRingHom
  have hμT : ∀ y, μT y = Algebra.TensorProduct.lmul' (MvPolynomial (Fin d) k) (π y) := fun _ => rfl
  have hμTf : μT f = 1 := by
    rw [hμT, hf, Algebra.FormallyUnramified.lmul_elem]
  let A' := Localization.Away f
  let μ : A' →+* A ⧸ IS := IsLocalization.Away.lift f (g := μT) (by rw [hμTf]; exact isUnit_one)
  have hμ : ∀ y, μ (algebraMap _ A' y) = μT y := fun y => IsLocalization.Away.lift_eq f _ y
  letI kA' : Algebra k A' := ((algebraMap A A').comp (algebraMap k A)).toAlgebra
  have hAT : ∀ a : A, algebraMap A A' a = algebraMap _ A' (a ⊗ₜ[MvPolynomial (Fin d) k] (1 : A ⧸ IS)) := by
    intro a
    rw [IsScalarTower.algebraMap_apply A (A ⊗[MvPolynomial (Fin d) k] (A ⧸ IS)) A']
    rfl
  have hμA : ∀ a, μ (algebraMap A A' a) = Ideal.Quotient.mk IS a := by
    intro a
    rw [hAT, hμ, hμT]
    simp [π]
  let r : A ⧸ IS →ₐ[k] A' :=
    { toRingHom := (algebraMap (A ⊗[MvPolynomial (Fin d) k] (A ⧸ IS)) A').comp
        (Algebra.TensorProduct.includeRight (R := MvPolynomial (Fin d) k) (A := A) (B := A ⧸ IS)).toRingHom
      commutes' := by
        intro c
        show algebraMap _ A' ((1 : A) ⊗ₜ[MvPolynomial (Fin d) k] algebraMap k (A ⧸ IS) c) =
          algebraMap A A' (algebraMap k A c)
        rw [hAT]
        congr 1
        have e1 : algebraMap k (A ⧸ IS) c = (MvPolynomial.C c : MvPolynomial (Fin d) k) • (1 : A ⧸ IS) := by
          rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply (MvPolynomial (Fin d) k) A (A ⧸ IS),
            IsScalarTower.algebraMap_apply k A (A ⧸ IS), hSA, MvPolynomial.aeval_C]
        have e2 : algebraMap k A c = (MvPolynomial.C c : MvPolynomial (Fin d) k) • (1 : A) := by
          rw [Algebra.smul_def, mul_one, hSA, MvPolynomial.aeval_C]
        rw [e1, e2, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
  refine ⟨A', inferInstance, inferInstance, kA', IsScalarTower.of_algebraMap_eq (fun _ => rfl), inferInstance, μ, r, hμA, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj f x
      have hy0 : μT y = 0 := by
        rw [← hμ, ← hy, map_mul, hx, zero_mul]
      have hfy : f * y ∈ RingHom.ker π := by
        rw [RingHom.mem_ker, map_mul, hf, elem_mul_eq_elem_mul_one_tmul, ← hμT, hy0,
          TensorProduct.tmul_zero, mul_zero]
      have hker : RingHom.ker π = IS.map
          (Algebra.TensorProduct.includeLeft : A →ₐ[MvPolynomial (Fin d) k] A ⊗[MvPolynomial (Fin d) k] (A ⧸ IS)) := by
        rw [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective _ IS) Function.surjective_id]
        have hk : RingHom.ker (Ideal.Quotient.mkₐ (MvPolynomial (Fin d) k) IS) = IS := by
          ext z; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
        rw [hk]
        have : RingHom.ker (AlgHom.id (MvPolynomial (Fin d) k) (A ⧸ IS)) = ⊥ := by
          ext z; simp [RingHom.mem_ker]
        rw [this, Ideal.map_bot, sup_bot_eq]
      rw [hker] at hfy
      have hmem : algebraMap _ A' (f * y) ∈ IS.map (algebraMap A A') := by
        have hle : Ideal.map (algebraMap (A ⊗[MvPolynomial (Fin d) k] (A ⧸ IS)) A')
            (IS.map (Algebra.TensorProduct.includeLeft : A →ₐ[MvPolynomial (Fin d) k]
              A ⊗[MvPolynomial (Fin d) k] (A ⧸ IS))) ≤ IS.map (algebraMap A A') := by
          rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
          intro a ha
          rw [Ideal.mem_comap, Ideal.mem_comap]
          show algebraMap _ A' (a ⊗ₜ[MvPolynomial (Fin d) k] (1 : A ⧸ IS)) ∈ _
          rw [← hAT]
          exact Ideal.mem_map_of_mem _ ha
        exact hle (Ideal.mem_map_of_mem _ hfy)
      rw [map_mul, ← hy, mul_comm, mul_assoc] at hmem
      have hu : IsUnit (algebraMap _ A' f ^ n * algebraMap _ A' f) :=
        ((IsLocalization.Away.algebraMap_isUnit f).pow n).mul (IsLocalization.Away.algebraMap_isUnit f)
      exact (Ideal.mul_unit_mem_iff_mem _ hu).mp hmem
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hμA, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
  · intro y
    show μ (algebraMap _ A' ((1 : A) ⊗ₜ[MvPolynomial (Fin d) k] y)) = y
    rw [hμ, hμT]
    simp [π]

theorem exists_etale_retraction_neighborhood (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (IS : Ideal A) (d : ℕ)
    (t : Fin d → A)
    (hEt : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) :
      MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.Etale) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra k A') (_ : IsScalarTower k A A'),
      Algebra.Etale A A' ∧ ∃ (μ : A' →+* A ⧸ IS) (r : A ⧸ IS →ₐ[k] A'),
        (∀ a, μ (algebraMap A A' a) = Ideal.Quotient.mk IS a) ∧
        RingHom.ker μ = IS.map (algebraMap A A') ∧ (∀ y, μ (r y) = y) := by
  exact exists_etale_retraction_neighborhood_aux k A IS d t hEt

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma mem_degree_zero_of_mem {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    x ∈ Q.piece 0 := by
  obtain ⟨_, hpiece⟩ := hQ
  have hν : IsIntegralOverIdeal (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2) x := by
    have := hx
    rw [← SetLike.mem_coe, hpiece] at this
    exact this
  rw [← SetLike.mem_coe, hpiece]
  obtain ⟨n, a, ha, hsum⟩ := hν
  refine ⟨n, a, fun i => ?_, hsum⟩
  exact (show (𝔠 ^ ((0 : ℕ × ℕ).1 + (0 : ℕ × ℕ).2) * IS ^ (0 : ℕ × ℕ).2) ^ i = ⊤ by simp) ▸ Submodule.mem_top

lemma isIntegral_of_mem_degree_zero {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) {x : K} (hx : x ∈ Q.piece 0) :
    IsIntegral A x := by
  obtain ⟨_, hpiece⟩ := hQ
  have h0 : IsIntegralOverIdeal (𝔠 ^ ((0 : ℕ × ℕ).1 + (0 : ℕ × ℕ).2) * IS ^ (0 : ℕ × ℕ).2) x := by
    have := hx
    rw [← SetLike.mem_coe, hpiece] at this
    exact this
  obtain ⟨n, a, -, hsum⟩ := h0
  classical
  refine ⟨Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (a (i + 1)) * Polynomial.X ^ (n - i), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (show n - i < n + 1 by omega)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    exact hsum

def degreeZeroSubalgebra (Q : BigradedData A K) : Subalgebra A K where
  carrier := Q.piece 0
  mul_mem' {x y} hx hy := by
    have := Q.mul_mem_piece 0 0 x y hx hy
    rwa [add_zero] at this
  one_mem' := Q.one_mem_piece
  add_mem' := (Q.piece 0).add_mem
  zero_mem' := (Q.piece 0).zero_mem
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (Q.piece 0).smul_mem a Q.one_mem_piece

lemma prod_add_eq_zero_iff (a b : ℕ × ℕ) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  omega

noncomputable def degreeZeroCharacter : Multiplicative (ℕ × ℕ) →* K where
  toFun a := if Multiplicative.toAdd a = 0 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, prod_add_eq_zero_iff]
    by_cases ha : Multiplicative.toAdd a = 0 <;> by_cases hb : Multiplicative.toAdd b = 0 <;> simp [ha, hb]

noncomputable def degreeZeroEval : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[A] K :=
  (AddMonoidAlgebra.lift K K (ℕ × ℕ) degreeZeroCharacter).restrictScalars A

lemma degreeZeroEval_single (ν : ℕ × ℕ) (x : K) : degreeZeroEval (A := A) (AddMonoidAlgebra.single ν x) = if ν = 0 then x else 0 := by
  simp only [degreeZeroEval, AlgHom.restrictScalars_apply, AddMonoidAlgebra.lift_single, degreeZeroCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  split_ifs <;> simp

lemma degreeZeroSubalgebra_eq_map (Q : BigradedData A K) : Subalgebra.map (degreeZeroEval (A := A)) Q.bigradedAlgebra = degreeZeroSubalgebra Q := by
  apply le_antisymm
  · rw [BigradedData.bigradedAlgebra, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨f, ⟨ν, x, hx, rfl⟩, rfl⟩
    change degreeZeroEval (A := A) (bigradedMonomial ν x) ∈ Q.piece 0
    rw [bigradedMonomial, degreeZeroEval_single]
    split_ifs with h
    · subst h; exact hx
    · exact (Q.piece 0).zero_mem
  · intro x hx
    refine ⟨bigradedMonomial 0 x, Q.bigradedMonomial_mem hx, ?_⟩
    exact (degreeZeroEval_single (A := A) 0 x).trans (if_pos rfl)

theorem gradedPiece_fg [IsNoetherianRing A] {Q : BigradedData A K} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS) (hfg : Q.bigradedAlgebra.FG)
    (ν : ℕ × ℕ) : (Q.piece ν).FG := by
  have hfg0 : (degreeZeroSubalgebra Q).FG := by
    rw [← degreeZeroSubalgebra_eq_map]
    exact hfg.map _
  haveI : Algebra.FiniteType A (degreeZeroSubalgebra Q) := (Subalgebra.fg_iff_finiteType _).1 hfg0
  haveI : Algebra.IsIntegral A (degreeZeroSubalgebra Q) :=
    (Subalgebra.isIntegral_iff _).2 fun y hy => isIntegral_of_mem_degree_zero hQ hy
  haveI : Module.Finite A (degreeZeroSubalgebra Q) := Algebra.IsIntegral.finite
  have hT : (Subalgebra.toSubmodule (degreeZeroSubalgebra Q)).FG :=
    Module.Finite.iff_fg.1 ‹Module.Finite A (degreeZeroSubalgebra Q)›
  exact Submodule.FG.of_le hT fun y hy => mem_degree_zero_of_mem hQ hy

end

section

lemma nonZeroDivisors_le_comap_of_flat {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] [Module.Flat A A'] :
    nonZeroDivisors A ≤ (nonZeroDivisors A').comap (algebraMap A A') := by
  intro r hr
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A') hr
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => hreg ?_, fun y hy => hreg ?_⟩
  · simpa [Algebra.smul_def, mul_comm] using hy
  · simpa [Algebra.smul_def, mul_comm] using hy

noncomputable def fractionMapOfFlat (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A'] [Module.Flat A A'] :
    FractionRing A →+* FractionRing A' :=
  IsLocalization.map (FractionRing A') (algebraMap A A') nonZeroDivisors_le_comap_of_flat

lemma fractionMapOfFlat_comp_algebraMap (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A'] [Module.Flat A A'] :
    (fractionMapOfFlat A A').comp (algebraMap A (FractionRing A)) =
      (algebraMap A' (FractionRing A')).comp (algebraMap A A') := by
  exact IsLocalization.map_comp _

end

section

noncomputable def baseChangeBySpan {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [Algebra A B] (ι : K →+* KB) (Q : BigradedData A K) : BigradedData B KB where
  piece ν := Submodule.span B (ι '' Q.piece ν)
  one_mem_piece := Submodule.subset_span ⟨1, Q.one_mem_piece, map_one ι⟩
  mul_mem_piece ν ν' x y hx hy := by
    have : x * y ∈ Submodule.span B (ι '' Q.piece ν) * Submodule.span B (ι '' Q.piece ν') :=
      Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * b, Q.mul_mem_piece ν ν' a b ha hb, map_mul ι a b⟩
  piece_step n n' := Submodule.span_mono (Set.image_mono (Q.piece_step n n'))
  baseIdeal := Q.baseIdeal.map (algebraMap A B)

lemma map_mem_gradedPiece_of_rees {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [Algebra A B] (φK : K →+* KB)
    (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) {Q : BigradedData A K}
    {QB : BigradedData B KB} {𝔠 IS : Ideal A} (hQ : IsReesData Q 𝔠 IS)
    (hQB : IsReesData QB (𝔠.map (algebraMap A B)) (IS.map (algebraMap A B))) {ν : ℕ × ℕ} {x : K}
    (hx : x ∈ Q.piece ν) : φK x ∈ QB.piece ν := by
  obtain ⟨_, hpiece⟩ := hQ
  obtain ⟨_, hpieceB⟩ := hQB
  have hx' : IsIntegralOverIdeal (𝔠 ^ (ν.1 + ν.2) * IS ^ ν.2) x := by
    have := hx
    rw [← SetLike.mem_coe, hpiece] at this
    exact this
  rw [← SetLike.mem_coe, hpieceB]
  obtain ⟨n, a, ha, hsum⟩ := hx'
  refine ⟨n, fun i => algebraMap A B (a i), fun i => ?_, ?_⟩
  · rw [← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.map_mul, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (ha i)
  · have h := congrArg φK hsum
    rw [map_zero, map_add, map_pow, map_sum] at h
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ← RingHom.comp_apply φK, hφK, RingHom.comp_apply]

end

section

open scoped TensorProduct

lemma eq_sum_gradedElements {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (s : Q.bigradedAlgebra) :
    s = ∑ ν ∈ (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support, Q.generator (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coeff_mem_gradedPiece Q s.2 ν) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  apply AddMonoidAlgebra.ext
  change (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff =
    (∑ ν ∈ (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support, AddMonoidAlgebra.single ν ((s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν)).coeff
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single _).symm

lemma coe_gradedElement {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) {ν : ℕ × ℕ} {x : K}
    (hx : x ∈ Q.piece ν) : ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single ν x := rfl

lemma algebraMap_reesAlgebra_eq_gradedElement {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (a : A)
    (h : algebraMap A K a ∈ Q.piece 0) : algebraMap A Q.bigradedAlgebra a = Q.generator h := by
  apply Subtype.ext
  rfl

lemma algebraMap_mem_degree_zero {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (a : A) :
    algebraMap A K a ∈ Q.piece 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (Q.piece 0).smul_mem a Q.one_mem_piece

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] (φK : K →+* KB) (Q : BigradedData A K) (QB : BigradedData B KB) (Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra)
  (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
    ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
      AddMonoidAlgebra.single ν (algebraMap B KB b * φK x))

include hΦ in
lemma tensorMap_tmul_coeff (b : B) (s : Q.bigradedAlgebra) (ν : ℕ × ℕ) :
    ((Φ (b ⊗ₜ s) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)).coeff ν =
      b • φK ((s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν) := by
  classical
  conv_lhs => rw [eq_sum_gradedElements Q s, TensorProduct.tmul_sum, map_sum, AddSubmonoidClass.coe_finsetSum,
    AddMonoidAlgebra.coeff_sum]
  rw [Finsupp.finsetSum_apply]
  simp only [hΦ, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [Algebra.smul_def]
  · simp only [Finsupp.mem_support_iff, not_not] at h
    rw [h, map_zero, smul_zero]

include hΦ in
lemma mem_span_image_of_mem {ν : ℕ × ℕ} {y : KB} (hy : y ∈ QB.piece ν) : y ∈ Submodule.span B (φK '' Q.piece ν) := by
  obtain ⟨t, ht⟩ := Φ.surjective (QB.generator hy)
  have hyt : y = ((Φ t : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)).coeff ν := by
    rw [ht]
    change y = (Finsupp.single ν y) ν
    rw [Finsupp.single_eq_same]
  rw [hyt]
  clear hyt ht
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | tmul b s =>
    rw [tensorMap_tmul_coeff (φK := φK) (Q := Q) (QB := QB) (Φ := Φ) hΦ b s ν]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, coeff_mem_gradedPiece Q s.2 ν, rfl⟩)
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem h₁ h₂

lemma gradedHom_congr {Λ : Type u} [CommRing Λ] (f : ∀ ν : ℕ × ℕ, QB.piece ν →+ Λ) {ν ν' : ℕ × ℕ} (h : ν = ν')
    {x x' : KB} (hxx : x = x') (hx : x ∈ QB.piece ν) (hx' : x' ∈ QB.piece ν') : f ν ⟨x, hx⟩ = f ν' ⟨x', hx'⟩ := by
  subst h
  subst hxx
  rfl

include hΦ in
lemma adjoin_low_degree_eq_of_map (hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν) (n₁ : ℕ)
    (hgen : Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} = Q.bigradedAlgebra) :
    Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (x : KB), x ∈ QB.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} = QB.bigradedAlgebra := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨ν, x, hx, -, rfl⟩
    exact QB.bigradedMonomial_mem hx
  · intro z hz
    have key : ∀ t : B ⊗[A] Q.bigradedAlgebra, ((Φ t : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) ∈
        Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (x : KB), x ∈ QB.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add t₁ t₂ h₁ h₂ =>
        rw [map_add, Subalgebra.coe_add]
        exact add_mem h₁ h₂
      | tmul b s =>
        have h1 : b ⊗ₜ[A] s = b • ((1 : B) ⊗ₜ[A] s) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, Subalgebra.coe_smul]
        refine Subalgebra.smul_mem _ ?_ b
        clear h1
        obtain ⟨s, hs⟩ := s
        have hs' : s ∈ Algebra.adjoin A
            {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} := by
          rw [hgen]; exact hs
        have hmem : ∀ f, f ∈ Algebra.adjoin A
            {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} →
            f ∈ Q.bigradedAlgebra := fun f hf => by rw [← hgen]; exact hf
        revert hs
        induction hs' using Algebra.adjoin_induction with
        | mem f hf =>
          obtain ⟨ν, x, hx, hlow, rfl⟩ := hf
          intro hs
          have e : (⟨bigradedMonomial ν x, hs⟩ : Q.bigradedAlgebra) = Q.generator hx := rfl
          rw [e]
          refine Algebra.subset_adjoin ⟨ν, φK x, hM ν x hx, hlow, ?_⟩
          rw [hΦ, map_one, one_mul]
          rfl
        | algebraMap a =>
          intro hs
          have e : (1 : B) ⊗ₜ[A] (⟨algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a, hs⟩ : Q.bigradedAlgebra) =
              (algebraMap A B a) • (1 : B ⊗[A] Q.bigradedAlgebra) := by
            have e' : (⟨algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a, hs⟩ : Q.bigradedAlgebra) =
                a • (1 : Q.bigradedAlgebra) := by
              apply Subtype.ext
              rw [Subalgebra.coe_smul, Subalgebra.coe_one, Algebra.smul_def, mul_one]
            rw [e', ← TensorProduct.smul_tmul, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
              Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
          rw [e, map_smul, map_one, Subalgebra.coe_smul, Subalgebra.coe_one]
          exact Subalgebra.smul_mem _ (one_mem _) _
        | add f g hf hg ihf ihg =>
          intro hs
          have e : (⟨f + g, hs⟩ : Q.bigradedAlgebra) = ⟨f, hmem f hf⟩ + ⟨g, hmem g hg⟩ := rfl
          rw [e, TensorProduct.tmul_add, map_add, Subalgebra.coe_add]
          exact add_mem (ihf _) (ihg _)
        | mul f g hf hg ihf ihg =>
          intro hs
          have e : (1 : B) ⊗ₜ[A] (⟨f * g, hs⟩ : Q.bigradedAlgebra) =
              ((1 : B) ⊗ₜ[A] (⟨f, hmem f hf⟩ : Q.bigradedAlgebra)) * ((1 : B) ⊗ₜ[A] (⟨g, hmem g hg⟩ : Q.bigradedAlgebra)) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            rfl
          rw [e, map_mul, Subalgebra.coe_mul]
          exact mul_mem (ihf _) (ihg _)
    obtain ⟨t, ht⟩ := Φ.surjective ⟨z, hz⟩
    have := key t
    rw [ht] at this
    exact this

include hΦ in
theorem presented_of_map (hφK : φK.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hM : ∀ ν x, x ∈ Q.piece ν → φK x ∈ QB.piece ν) (n₁ : ℕ) (hP : Q.IsPresentedInDegree n₁) : QB.IsPresentedInDegree n₁ := by
  have hgenB := adjoin_low_degree_eq_of_map (φK := φK) (Q := Q) (QB := QB) (Φ := Φ) hΦ hM n₁ hP.1
  refine ⟨hgenB, ?_⟩
  intro Λ _ f hf1 hfmul
  have hB0 : ∀ b : B, algebraMap B KB b ∈ QB.piece 0 := fun b => algebraMap_mem_degree_zero QB b
  have hlow0 : (0 : ℕ × ℕ).1 + (0 : ℕ × ℕ).2 ≤ n₁ := by simp
  let β : B →+* Λ :=
    { toFun := fun b => f 0 ⟨algebraMap B KB b, hB0 b⟩
      map_one' := by
        change f 0 ⟨algebraMap B KB 1, hB0 1⟩ = 1
        rw [← hf1]
        exact gradedHom_congr QB f rfl (map_one _) _ _
      map_mul' := fun b b' => by
        change f 0 ⟨algebraMap B KB (b * b'), hB0 _⟩ = f 0 ⟨algebraMap B KB b, hB0 b⟩ * f 0 ⟨algebraMap B KB b', hB0 b'⟩
        rw [← hfmul 0 0 ⟨_, hB0 b⟩ ⟨_, hB0 b'⟩ (by simp)]
        exact gradedHom_congr QB f (add_zero 0).symm (map_mul _ b b') _ _
      map_zero' := by
        change f 0 ⟨algebraMap B KB 0, hB0 0⟩ = 0
        rw [← (f 0).map_zero]
        exact gradedHom_congr QB f rfl (map_zero _) _ _
      map_add' := fun b b' => by
        change f 0 ⟨algebraMap B KB (b + b'), hB0 _⟩ = f 0 ⟨algebraMap B KB b, hB0 b⟩ + f 0 ⟨algebraMap B KB b', hB0 b'⟩
        rw [← (f 0).map_add]
        exact gradedHom_congr QB f rfl (map_add _ b b') _ _ }
  have hβ : ∀ b, β b = f 0 ⟨algebraMap B KB b, hB0 b⟩ := fun _ => rfl
  let j : ∀ ν, Q.piece ν →+ QB.piece ν := fun ν =>
    { toFun := fun x => ⟨φK x.1, hM ν x.1 x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let g : ∀ ν, Q.piece ν →+ Λ := fun ν => (f ν).comp (j ν)
  have hg1 : g 0 ⟨1, Q.one_mem_piece⟩ = 1 := by
    change f 0 ⟨φK 1, hM 0 1 Q.one_mem_piece⟩ = 1
    rw [← hf1]
    exact gradedHom_congr QB f rfl (map_one φK) _ _
  have hgmul : ∀ (ν ν' : ℕ × ℕ) (x : Q.piece ν) (y : Q.piece ν'), (ν + ν').1 + (ν + ν').2 ≤ n₁ →
      g (ν + ν') ⟨x * y, Q.mul_mem_piece ν ν' x y x.2 y.2⟩ = g ν x * g ν' y := by
    intro ν ν' x y hle
    change f (ν + ν') ⟨φK (x.1 * y.1), hM _ _ (Q.mul_mem_piece ν ν' x y x.2 y.2)⟩ =
      f ν ⟨φK x.1, hM ν x.1 x.2⟩ * f ν' ⟨φK y.1, hM ν' y.1 y.2⟩
    rw [← hfmul ν ν' ⟨φK x.1, hM ν x.1 x.2⟩ ⟨φK y.1, hM ν' y.1 y.2⟩ hle]
    exact gradedHom_congr QB f rfl (map_mul φK x.1 y.1) _ _
  obtain ⟨FQ, hFQ, -⟩ := hP.2 Λ g hg1 hgmul
  letI : Algebra A Λ := (β.comp (algebraMap A B)).toAlgebra
  have hFQA : ∀ a : A, FQ (algebraMap A Q.bigradedAlgebra a) = algebraMap A Λ a := by
    intro a
    rw [algebraMap_reesAlgebra_eq_gradedElement Q a (algebraMap_mem_degree_zero Q a),
      hFQ 0 ⟨_, algebraMap_mem_degree_zero Q a⟩ hlow0]
    change f 0 ⟨φK (algebraMap A K a), _⟩ = f 0 ⟨algebraMap B KB (algebraMap A B a), hB0 _⟩
    exact gradedHom_congr QB f rfl (by rw [← RingHom.comp_apply φK, hφK, RingHom.comp_apply]) _ _
  let βA : B →ₐ[A] Λ := { β with commutes' := fun _ => rfl }
  let FQA : Q.bigradedAlgebra →ₐ[A] Λ := { FQ with commutes' := hFQA }
  let T : B ⊗[A] Q.bigradedAlgebra →ₐ[A] Λ := Algebra.TensorProduct.productMap βA FQA
  have hT : ∀ b s, T (b ⊗ₜ s) = β b * FQ s := fun b s => by
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    rfl
  let F : QB.bigradedAlgebra →+* Λ := T.toRingHom.comp (Φ.symm : QB.bigradedAlgebra →+* B ⊗[A] Q.bigradedAlgebra)
  have hFΦ : ∀ t, F (Φ t) = T t := fun t => by
    change T (Φ.symm (Φ t)) = T t
    rw [AlgEquiv.symm_apply_apply]
  have hFalg : ∀ b : B, F (algebraMap B QB.bigradedAlgebra b) = β b := by
    intro b
    change T (Φ.symm (algebraMap B QB.bigradedAlgebra b)) = β b
    rw [AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hT,
      map_one, mul_one]
  have hFprop : ∀ (ν : ℕ × ℕ) (y : QB.piece ν), ν.1 + ν.2 ≤ n₁ → F (QB.generator y.2) = f ν y := by
    rintro ν ⟨y, hy⟩ hle
    have hspanle : Submodule.span B (φK '' Q.piece ν) ≤ QB.piece ν := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact hM ν x hx
    have hys := mem_span_image_of_mem (φK := φK) (Q := Q) (QB := QB) (Φ := Φ) hΦ hy
    change F (QB.generator hy) = f ν ⟨y, hy⟩
    revert hy
    induction hys using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      intro hy
      have e : QB.generator hy = Φ ((1 : B) ⊗ₜ[A] Q.generator hx) := by
        apply Subtype.ext
        rw [hΦ, map_one, one_mul]
        rfl
      rw [e, hFΦ, hT, map_one, one_mul, hFQ ν ⟨x, hx⟩ hle]
      rfl
    | zero =>
      intro hy
      have e : QB.generator hy = 0 := by
        apply Subtype.ext
        change AddMonoidAlgebra.single ν 0 = 0
        exact AddMonoidAlgebra.single_zero _
      rw [e, map_zero]
      exact (f ν).map_zero.symm
    | add x y hx hy ihx ihy =>
      intro hxy
      have e : QB.generator hxy = QB.generator (hspanle hx) + QB.generator (hspanle hy) := by
        apply Subtype.ext
        change AddMonoidAlgebra.single ν (x + y) = AddMonoidAlgebra.single ν x + AddMonoidAlgebra.single ν y
        exact AddMonoidAlgebra.single_add _ _ _
      rw [e, map_add, ihx, ihy, ← (f ν).map_add]
      rfl
    | smul b x hx ih =>
      intro hbx
      have e : QB.generator hbx = algebraMap B QB.bigradedAlgebra b * QB.generator (hspanle hx) := by
        rw [← Algebra.smul_def]
        apply Subtype.ext
        change AddMonoidAlgebra.single ν (b • x) = b • AddMonoidAlgebra.single ν x
        exact (AddMonoidAlgebra.smul_single _ _ _).symm
      rw [e, map_mul, hFalg, ih, hβ, ← hfmul 0 ν ⟨_, hB0 b⟩ ⟨x, hspanle hx⟩ (by simpa using hle)]
      exact (gradedHom_congr QB f (zero_add ν).symm (Algebra.smul_def b x) _ _).symm
  refine ⟨F, hFprop, fun F' hF' => ?_⟩
  apply RingHom.ext
  rintro ⟨z, hz⟩
  have hz' : z ∈ Algebra.adjoin B
      {f | ∃ (ν : ℕ × ℕ) (x : KB), x ∈ QB.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} := by
    rw [hgenB]; exact hz
  have hmem : ∀ w, w ∈ Algebra.adjoin B
      {f | ∃ (ν : ℕ × ℕ) (x : KB), x ∈ QB.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} →
      w ∈ QB.bigradedAlgebra := fun w hw => by rw [← hgenB]; exact hw
  revert hz
  induction hz' using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨ν, x, hx, hlow, rfl⟩ := hw
    intro hz
    have e : (⟨bigradedMonomial ν x, hz⟩ : QB.bigradedAlgebra) = QB.generator hx := rfl
    rw [e, hF' ν ⟨x, hx⟩ hlow, hFprop ν ⟨x, hx⟩ hlow]
  | algebraMap b =>
    intro hz
    have e : (⟨algebraMap B (AddMonoidAlgebra KB (ℕ × ℕ)) b, hz⟩ : QB.bigradedAlgebra) = QB.generator (hB0 b) := rfl
    rw [e, hF' 0 ⟨_, hB0 b⟩ hlow0, hFprop 0 ⟨_, hB0 b⟩ hlow0]
  | add w w' hw hw' ihw ihw' =>
    intro hz
    have e : (⟨w + w', hz⟩ : QB.bigradedAlgebra) = ⟨w, hmem w hw⟩ + ⟨w', hmem w' hw'⟩ := rfl
    rw [e, map_add, map_add, ihw, ihw']
  | mul w w' hw hw' ihw ihw' =>
    intro hz
    have e : (⟨w * w', hz⟩ : QB.bigradedAlgebra) = ⟨w, hmem w hw⟩ * ⟨w', hmem w' hw'⟩ := rfl
    rw [e, map_mul, map_mul, ihw, ihw']

end

section

open scoped TensorProduct Pointwise

variable {A' K' B KB B₀ K₀ : Type u} [CommRing A'] [CommRing K'] [Algebra A' K'] [CommRing B] [CommRing KB]
  [Algebra B KB] [Algebra A' B] [CommRing B₀] [CommRing K₀] [Algebra B₀ K₀] [Algebra A' B₀]
  (φK' : K' →+* KB) (Q' : BigradedData A' K') (QB : BigradedData B KB) (Φ : B ⊗[A'] Q'.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra)
  (hΦ : ∀ (ν : ℕ × ℕ) (x : K') (hx : x ∈ Q'.piece ν) (b : B),
    ((Φ (b ⊗ₜ Q'.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
      AddMonoidAlgebra.single ν (algebraMap B KB b * φK' x))
  (ι : K' →+* K₀) (hι : ∀ (a : A') (z : K'), ι (a • z) = algebraMap A' B₀ a • ι z)
  (I₀ : Ideal B₀) (m : ℕ) (θ : B →+* B₀ ⧸ I₀ ^ m) (hθ0 : ∀ a ∈ QB.baseIdeal ^ m, θ a = 0)
  (hθA : ∀ a, θ (algebraMap A' B a) = Ideal.Quotient.mk _ (algebraMap A' B₀ a))

include hΦ hι hθ0 hθA in
theorem map_mem_pow_smul_span_of_mem (ν : ℕ × ℕ) (y : K') (hy : y ∈ Q'.piece ν) (h : φK' y ∈ QB.baseIdeal ^ m • QB.piece ν) :
    ι y ∈ I₀ ^ m • Submodule.span B₀ (ι '' Q'.piece ν) := by
  classical
  let N₀ : Submodule B₀ K₀ := Submodule.span B₀ (ι '' Q'.piece ν)
  let T := N₀ ⧸ (I₀ ^ m • (⊤ : Submodule B₀ N₀))
  letI : Module A' T := Module.compHom T (θ.comp (algebraMap A' B))
  have hmemN : ∀ s : Q'.bigradedAlgebra, ι ((s : AddMonoidAlgebra K' (ℕ × ℕ)).coeff ν) ∈ N₀ :=
    fun s => Submodule.subset_span ⟨_, coeff_mem_gradedPiece Q' s.2 ν, rfl⟩
  let c : Q'.bigradedAlgebra → T := fun s => Submodule.Quotient.mk ⟨_, hmemN s⟩
  have hc_add : ∀ s s', c (s + s') = c s + c s' := by
    intro s s'
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    change ι (((s : AddMonoidAlgebra K' (ℕ × ℕ)) + (s' : AddMonoidAlgebra K' (ℕ × ℕ))).coeff ν) =
      ι ((s : AddMonoidAlgebra K' (ℕ × ℕ)).coeff ν) + ι ((s' : AddMonoidAlgebra K' (ℕ × ℕ)).coeff ν)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  have hc_smul : ∀ (a : A') s, c (a • s) = θ (algebraMap A' B a) • c s := by
    intro a s
    change Submodule.Quotient.mk _ = θ (algebraMap A' B a) • Submodule.Quotient.mk _
    rw [hθA, Module.Quotient.mk_smul_mk]
    congr 1
    apply Subtype.ext
    change ι ((a • (s : AddMonoidAlgebra K' (ℕ × ℕ))).coeff ν) =
      algebraMap A' B₀ a • ι ((s : AddMonoidAlgebra K' (ℕ × ℕ)).coeff ν)
    rw [AddMonoidAlgebra.coeff_smul_apply, hι]
  let M2 : B →ₗ[A'] Q'.bigradedAlgebra →ₗ[A'] T :=
    LinearMap.mk₂ A' (fun b s => θ b • c s)
      (fun b b' s => by simp only [map_add, add_smul])
      (fun a b s => by
        change θ (a • b) • c s = θ (algebraMap A' B a) • θ b • c s
        rw [Algebra.smul_def, map_mul, mul_smul])
      (fun b s s' => by simp only [hc_add, smul_add])
      (fun a b s => by
        change θ b • c (a • s) = θ (algebraMap A' B a) • θ b • c s
        rw [hc_smul, smul_comm])
  let L := TensorProduct.lift M2
  have hL : ∀ b s, L (b ⊗ₜ s) = θ b • c s := fun b s => rfl
  have hLB : ∀ (b : B) (t : B ⊗[A'] Q'.bigradedAlgebra), L (b • t) = θ b • L t := by
    intro b t
    induction t using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul b' s => rw [TensorProduct.smul_tmul', hL, hL, smul_eq_mul, map_mul, mul_smul]
    | add t t' ht ht' => rw [smul_add, map_add, map_add, ht, ht', smul_add]
  have hgen0 : ∀ z (hz : z ∈ QB.baseIdeal ^ m • QB.piece ν),
      L (Φ.symm (QB.generator (Submodule.smul_le_right hz))) = 0 := by
    intro z hz
    induction hz using Submodule.smul_induction_on' with
    | smul j hj w hw =>
      have e : QB.generator (Submodule.smul_le_right (Submodule.smul_mem_smul hj hw)) = j • QB.generator hw := by
        apply Subtype.ext
        change AddMonoidAlgebra.single ν (j • w) = j • AddMonoidAlgebra.single ν w
        exact (AddMonoidAlgebra.smul_single _ _ _).symm
      rw [e, map_smul, hLB, hθ0 j hj, zero_smul]
    | add z hz z' hz' ihz ihz' =>
      have e : QB.generator (Submodule.smul_le_right (Submodule.add_mem _ hz hz')) =
          QB.generator (Submodule.smul_le_right hz) + QB.generator (Submodule.smul_le_right hz') := by
        apply Subtype.ext
        change AddMonoidAlgebra.single ν (z + z') = AddMonoidAlgebra.single ν z + AddMonoidAlgebra.single ν z'
        exact AddMonoidAlgebra.single_add _ _ _
      rw [e, map_add, map_add, ihz, ihz', add_zero]
  have e1 : QB.generator (Submodule.smul_le_right h) = Φ ((1 : B) ⊗ₜ[A'] Q'.generator hy) := by
    apply Subtype.ext
    rw [hΦ, map_one, one_mul]
    rfl
  have h0 := hgen0 _ h
  rw [e1, AlgEquiv.symm_apply_apply, hL, map_one, one_smul] at h0
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
  have h2 := Submodule.mem_map_of_mem (f := N₀.subtype) h1
  rw [Submodule.map_smul'', Submodule.map_subtype_top] at h2
  have hco : ((Q'.generator hy : Q'.bigradedAlgebra) : AddMonoidAlgebra K' (ℕ × ℕ)).coeff ν = y := by
    change (Finsupp.single ν y) ν = y
    exact Finsupp.single_eq_same
  change ι (((Q'.generator hy : Q'.bigradedAlgebra) : AddMonoidAlgebra K' (ℕ × ℕ)).coeff ν) ∈ I₀ ^ m • N₀ at h2
  rw [hco] at h2
  exact h2

end

section

lemma exists_pow_smul_eq_of_mem_span_image {A' K' B₀ K₀ : Type u} [CommRing A'] [CommRing K'] [Algebra A' K'] [CommRing B₀] [CommRing K₀]
    [Algebra A' B₀] [Algebra B₀ K₀] (g₀ : A') [IsLocalization.Away g₀ B₀] (ι : K' →+* K₀)
    (hι : ∀ (a : A') (z : K'), ι (a • z) = algebraMap A' B₀ a • ι z) (N : Submodule A' K') {x : K₀}
    (hx : x ∈ Submodule.span B₀ (ι '' N)) :
    ∃ (n : ℕ) (y : K'), y ∈ N ∧ algebraMap A' B₀ (g₀ ^ n) • x = ι y := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨0, y, hy, by rw [pow_zero, map_one, one_smul]⟩
  | zero => exact ⟨0, 0, N.zero_mem, by rw [smul_zero, map_zero]⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨n₁, y₁, hy₁, e₁⟩ := h₁
    obtain ⟨n₂, y₂, hy₂, e₂⟩ := h₂
    refine ⟨n₁ + n₂, g₀ ^ n₂ • y₁ + g₀ ^ n₁ • y₂, N.add_mem (N.smul_mem _ hy₁) (N.smul_mem _ hy₂), ?_⟩
    rw [map_add, hι, hι, ← e₁, ← e₂, smul_add, smul_smul, smul_smul, ← map_mul, ← map_mul, ← pow_add, ← pow_add,
      add_comm n₂ n₁]
  | smul b z _ h =>
    obtain ⟨n, y, hy, e⟩ := h
    obtain ⟨⟨a, _, ⟨k, rfl⟩⟩, hak⟩ := IsLocalization.surj (Submonoid.powers g₀) b
    simp only at hak
    refine ⟨n + k, a • y, N.smul_mem a hy, ?_⟩
    rw [hι, ← e, smul_smul, smul_smul, ← hak, pow_add, map_mul]
    congr 1
    ring

end

section

variable {k : Type u} [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

noncomputable def powerSubringEquiv {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] (I : Ideal R)
    (I' : Ideal R') (e : ℕ) (β : R ⧸ I ≃+* R' ⧸ I') : powerSubalgebra k I (p ^ e) ≃+* powerSubalgebra k I' (p ^ e) where
  toFun c := ⟨β (c : R ⧸ I), by
    obtain ⟨a, ha⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_eq_pow_of_mem_frobeniusImage k p I e c c.2
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (β (Ideal.Quotient.mk I a))
    rw [ha, map_pow, ← ha']
    exact pow_mem_frobeniusPowerSubalgebra k I' (p ^ e) a'⟩
  invFun c := ⟨β.symm (c : R' ⧸ I'), by
    obtain ⟨a, ha⟩ := Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_eq_pow_of_mem_frobeniusImage k p I' e c c.2
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (β.symm (Ideal.Quotient.mk I' a))
    rw [ha, map_pow, ← ha']
    exact pow_mem_frobeniusPowerSubalgebra k I (p ^ e) a'⟩
  left_inv c := Subtype.ext (β.symm_apply_apply c.1)
  right_inv c := Subtype.ext (β.apply_symm_apply c.1)
  map_mul' a b := Subtype.ext (map_mul β a.1 b.1)
  map_add' a b := Subtype.ext (map_add β a.1 b.1)

lemma coe_powerSubringEquiv_apply {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] (I : Ideal R)
    (I' : Ideal R') (e : ℕ) (β : R ⧸ I ≃+* R' ⧸ I') (c : powerSubalgebra k I (p ^ e)) :
    ((powerSubringEquiv p I I' e β c : powerSubalgebra k I' (p ^ e)) : R' ⧸ I') = β (c : R ⧸ I) := rfl

theorem exists_powerSubring_section_lift {B : Type u} [CommRing B] [Algebra k B] (I : Ideal B) [I.IsPrime] (e m : ℕ)
    (hm : m ≤ p ^ e) (ρ : B →+* B) (hρk : ∀ c, ρ (algebraMap k B c) = algebraMap k B c)
    (hρI : ∀ x ∈ I, ρ x = 0) (hρ : ∀ x, ρ x - x ∈ I) (κ : powerSubalgebra k I (p ^ e) →ₐ[k] B ⧸ I ^ m)
    (hκ : ∀ x, κ ⟨_, pow_mem_frobeniusPowerSubalgebra k I (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) :
    ∃ σ : powerSubalgebra k I (p ^ e) →ₐ[k] B, ∀ c, Ideal.Quotient.mk (I ^ m) (σ c) = κ c := by
  let ρa : B →ₐ[k] B := { ρ with commutes' := hρk }
  let ρb : B ⧸ I →ₐ[k] B := Ideal.Quotient.liftₐ I ρa hρI
  refine ⟨ρb.comp (powerSubalgebra k I (p ^ e)).val, fun c => ?_⟩
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mem_frobeniusImage k p I e c c.2
  have hc : c = ⟨_, pow_mem_frobeniusPowerSubalgebra k I (p ^ e) a⟩ := Subtype.ext ha
  rw [hc, hκ]
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, map_pow]
  have hρb : ρb (Ideal.Quotient.mk I a) = ρ a := rfl
  rw [hρb, ← map_pow (Ideal.Quotient.mk (I ^ m)) (ρ a), ← map_pow (Ideal.Quotient.mk (I ^ m)) a, Ideal.Quotient.eq]
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim (ρ a ^ p ^ e - a ^ p ^ e) 0]
    exact Ideal.zero_mem _
  · haveI : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
    rw [← sub_pow_char_pow]
    exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow (hρ a) _)

end

section

theorem quotientMap_localizationAway_etale {A' B : Type u} [CommRing A'] [CommRing B] [Algebra A' B] (g : A') [IsLocalization.Away g B]
    (I : Ideal A') [I.IsPrime] (hg : g ∉ I) (J : Ideal B) (hJ : J = I.map (algebraMap A' B)) :
    (Ideal.quotientMap J (algebraMap A' B) (show I ≤ J.comap (algebraMap A' B) by rw [hJ]; exact Ideal.le_comap_map)).Etale := by
  subst hJ
  have hloc : IsLocalization.Away (Ideal.Quotient.mk I g) (B ⧸ I.map (algebraMap A' B)) := by
    have := (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (A' ⧸ I) (Submonoid.powers g)) (B ⧸ I.map (algebraMap A' B)))
    rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at this
  have := Algebra.Etale.of_isLocalizationAway (R := A' ⧸ I) (A := B ⧸ I.map (algebraMap A' B)) (Ideal.Quotient.mk I g)
  exact RingHom.etale_algebraMap.mpr this

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods

private lemma jets_isUnit_mk_of_sub_mem {R : Type u} [CommRing R] (I J : Ideal R) (N : ℕ) (hIJ : I ^ N ≤ J)
    {x y : R} (hx : IsUnit x) (hxy : y - x ∈ I) : IsUnit (Ideal.Quotient.mk J y) := by
  have hnil : IsNilpotent (Ideal.Quotient.mk J (y - x)) :=
    ⟨N, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hIJ (Ideal.pow_mem_pow hxy N)⟩
  have h := hnil.isUnit_add_left_of_commute (hx.map (Ideal.Quotient.mk J)) (Commute.all _ _)
  rwa [map_sub, add_sub_cancel] at h

private lemma jets_exists_sub_mem_of_isUnit {R L B : Type u} [CommRing R] [CommRing L] [CommRing B] [Algebra R L]
    [Algebra R B] [Algebra L B] [IsScalarTower R L B] (f : R) [IsLocalization.Away f B] (J : Ideal L) (J' : Ideal B)
    (hJ : J.map (algebraMap L B) ≤ J') (hf : IsUnit (Ideal.Quotient.mk J (algebraMap R L f))) (b : B) :
    ∃ l : L, b - algebraMap L B l ∈ J' := by
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers f) b
  simp only at hb
  obtain ⟨u, hu⟩ := hf.pow n
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : L ⧸ J)
  refine ⟨algebraMap R L a * v, ?_⟩
  have hunit : IsUnit (algebraMap R B (f ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit f).pow n
  have h1 : v * algebraMap R L (f ^ n) - 1 ∈ J := by
    rw [← Ideal.Quotient.eq, map_one, map_mul, hv, map_pow, map_pow, ← hu, Units.inv_mul]
  have h2 : (b - algebraMap L B (algebraMap R L a * v)) * algebraMap R B (f ^ n) =
      -(algebraMap L B (algebraMap R L a) * algebraMap L B (v * algebraMap R L (f ^ n) - 1)) := by
    rw [sub_mul, hb, IsScalarTower.algebraMap_apply R L B (f ^ n), IsScalarTower.algebraMap_apply R L B a]
    simp only [map_mul, map_sub, map_one]
    ring
  have h3 : (b - algebraMap L B (algebraMap R L a * v)) * algebraMap R B (f ^ n) ∈ J' := by
    rw [h2]; exact J'.neg_mem (J'.mul_mem_left _ (hJ (Ideal.mem_map_of_mem _ h1)))
  exact (Ideal.mul_unit_mem_iff_mem J' hunit).1 h3

set_option maxHeartbeats 1600000 in
theorem exists_etale_neighborhood_with_jets : Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist.{u} := by
  unfold Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist
  intro k _ _ p _ _ A _ _ _ _ c IS Q hQ hfg hP hsm d t het s ed hed horth hsum
  obtain ⟨A', _, _, _, _, hEt, μ, r, hμ, hker, hr⟩ := exists_etale_retraction_neighborhood k A IS d t het
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set IS' : Ideal A' := IS.map (algebraMap A A') with hIS'
  haveI hIS'P : IS'.IsPrime := by rw [← hker]; exact RingHom.ker_isPrime μ
  have hmemIS' : ∀ x : A', x ∈ IS' ↔ μ x = 0 := fun x => by rw [← hker, RingHom.mem_ker]
  have hcomap : IS'.comap (algebraMap A A') = IS := by
    ext a; rw [Ideal.mem_comap, hmemIS', hμ, Ideal.Quotient.eq_zero_iff_mem]
  haveI : Algebra.FiniteType k A' := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : IsReduced A' := isReduced_of_etale (A := A)
  haveI : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing k A'
  refine ⟨A', inferInstance, inferInstance, inferInstance, inferInstance, hEt, hIS'P, hcomap, inferInstance,
    inferInstance, r, ?_, ?_⟩
  · intro x; rw [hmemIS', map_sub, hr, hμ, sub_self]
  intro e m hm1 hme Q' hQ' n₁ hpres
  have hQ'b : Q'.baseIdeal = IS' := hQ'.1
  have hQ'fg : Q'.bigradedAlgebra.FG := normalBirees_fg k A' (FractionRing A') _ _ Q' hQ'
  have hQ'pieces : ∀ ν, (Q'.piece ν).FG := gradedPiece_fg hQ' hQ'fg
  have hφ₀ := fractionMapOfFlat_comp_algebraMap A A'
  set φ₀ := fractionMapOfFlat A A' with hφ₀def
  
  let αk : A ⧸ IS →ₐ[k] A' ⧸ IS' := Ideal.quotientMapₐ IS' (IsScalarTower.toAlgHom k A A') Ideal.le_comap_map
  have hαk : ∀ a : A, αk (Ideal.Quotient.mk IS a) = Ideal.Quotient.mk IS' (algebraMap A A' a) := fun a => rfl
  have hαbij : Function.Bijective αk := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hαk, Ideal.Quotient.eq_zero_iff_mem, hmemIS', hμ] at hx
      exact hx
    · intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (μ y)
      refine ⟨Ideal.Quotient.mk IS a, ?_⟩
      rw [hαk, Ideal.Quotient.eq, hmemIS', map_sub, hμ, ha, sub_self]
  let αe : (A ⧸ IS) ≃ₐ[k] (A' ⧸ IS') := AlgEquiv.ofBijective αk hαbij
  haveI hsm' : Algebra.Smooth k (A' ⧸ Q'.baseIdeal) := by rw [hQ'b]; exact Algebra.Smooth.of_equiv αe
  haveI : Q'.baseIdeal.IsPrime := by rw [hQ'b]; exact hIS'P
  have hed' : ∀ D ∈ s, φ₀ (ed D) ∈ Q'.piece 0 ∧ IsIdempotentElem (φ₀ (ed D)) := fun D hD =>
    ⟨map_mem_gradedPiece_of_rees φ₀ hφ₀ hQ hQ' (hed D hD).1, (hed D hD).2.map φ₀⟩
  have horth' : ∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → φ₀ (ed D) * φ₀ (ed D') = 0 := fun D hD D' hD' hne => by
    rw [← map_mul, horth D hD D' hD' hne, map_zero]
  have hsum' : ∑ D ∈ s, φ₀ (ed D) = 1 := by rw [← map_sum, hsum, map_one]
  obtain ⟨g, hg, hAJ⟩ := exists_adapted_jet_after_localization k p A' (FractionRing A') Q' e m n₁ inferInstance hsm'
    hQ'pieces hme s (fun D => φ₀ (ed D)) hed' horth' hsum'
  rw [hQ'b] at hg
  set g₁ : A' := r (μ g) with hg₁
  have hg₁g : g₁ - g ∈ IS' := by rw [hmemIS', map_sub, hg₁, hr, sub_self]
  have hg₁IS : g₁ ∉ IS' := fun h => hg (by simpa using IS'.sub_mem h hg₁g)
  have hgg : g * g₁ ∉ IS' := fun h => (hIS'P.mem_or_mem h).elim hg hg₁IS
  refine ⟨g * g₁, hgg, ?_⟩
  intro B _ _ _ _ _ QB ab hQB
  
  set L := Localization.Away g with hLdef
  set K' := FractionRing A' with hK'def
  set KL := Localization.Away (algebraMap A' K' g) with hKLdef
  letI instLKL : Algebra L KL := (Localization.awayMap (algebraMap A' K') g).toAlgebra
  set Q'' : BigradedData L KL := baseChangeBySpan (algebraMap K' KL) Q' with hQ''def
  have hQ''b : Q''.baseIdeal = IS'.map (algebraMap A' L) := by rw [hQ''def, ← hQ'b]; rfl
  have hgL : IsUnit (algebraMap A' L g) := IsLocalization.Away.algebraMap_isUnit g
  haveI hILP : Q''.baseIdeal.IsPrime := by
    rw [hQ''b]
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) L IS' hIS'P
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).2 hg)
  obtain ⟨κL, hκL⟩ := exists_frobenius_power_lift k p L Q''.baseIdeal e m hILP.isRadical hme
  obtain ⟨J, w, piece, hJb, hJ, hpiece, hwe⟩ := hAJ Q'' (by rw [hQ''b, hQ'b]) (fun ν => rfl) κL hκL
  
  have hgB : IsUnit (algebraMap A' B (g * g₁)) := IsLocalization.Away.algebraMap_isUnit (g * g₁)
  have hgB1 : IsUnit (algebraMap A' B g) := isUnit_of_mul_isUnit_left (by rwa [← map_mul])
  have hg₁B : IsUnit (algebraMap A' B g₁) := isUnit_of_mul_isUnit_right (by rwa [← map_mul])
  letI : Algebra L B := (IsLocalization.Away.lift g hgB1 : L →+* B).toAlgebra
  have hLB : ∀ a : A', algebraMap L B (algebraMap A' L a) = algebraMap A' B a := fun a =>
    IsLocalization.Away.lift_eq g hgB1 a
  haveI : IsScalarTower A' L B := IsScalarTower.of_algebraMap_eq (fun a => (hLB a).symm)
  have hIB : QB.baseIdeal = IS'.map (algebraMap A' B) := by
    rw [hQB.1, hIS', Ideal.map_map]
  have hQB' : IsReesData QB ((c.map (algebraMap A A')).map (algebraMap A' B)) (IS'.map (algebraMap A' B)) := by
    rw [Ideal.map_map, hIS', Ideal.map_map]; exact hQB
  have hILB : Q''.baseIdeal.map (algebraMap L B) = QB.baseIdeal := by
    rw [hQ''b, hIB, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  haveI hIBP : QB.baseIdeal.IsPrime := by
    rw [hIB]
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (g * g₁)) B IS' hIS'P
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime (g * g₁)).2 hgg)
  
  have hunitL : ∀ (J₀ : Ideal L) (N : ℕ), Q''.baseIdeal ^ N ≤ J₀ →
      IsUnit (Ideal.Quotient.mk J₀ (algebraMap A' L (g * g₁))) := by
    intro J₀ N hN
    refine jets_isUnit_mk_of_sub_mem Q''.baseIdeal J₀ N hN (x := algebraMap A' L (g * g)) (by rw [map_mul]; exact hgL.mul hgL) ?_
    rw [← map_sub, ← mul_sub, hQ''b]
    exact Ideal.mem_map_of_mem _ (IS'.mul_mem_left g hg₁g)
  
  haveI : Algebra.Etale A' B := Algebra.Etale.of_isLocalizationAway (g * g₁)
  haveI : Module.Flat A' B := IsLocalization.flat B (Submonoid.powers (g * g₁))
  have hφ₁ := fractionMapOfFlat_comp_algebraMap A' B
  set φ₁ := fractionMapOfFlat A' B with hφ₁def
  have hφ₁g : IsUnit (φ₁ (algebraMap A' K' g)) := by
    have := congrArg (fun f => f g) hφ₁
    simp only [RingHom.comp_apply] at this
    rw [this]; exact hgB1.map _
  let φ : KL →+* FractionRing B := IsLocalization.Away.lift (algebraMap A' K' g) hφ₁g
  have hφι : ∀ z : K', φ (algebraMap K' KL z) = φ₁ z := fun z => IsLocalization.Away.lift_eq _ hφ₁g z
  have hLKL : ∀ a : A', algebraMap L KL (algebraMap A' L a) = algebraMap K' KL (algebraMap A' K' a) := fun a =>
    by
      change IsLocalization.Away.map L KL (algebraMap A' K') g (algebraMap A' L a) = _
      simp [IsLocalization.Away.map, IsLocalization.map_eq]
  have hφ : φ.comp (algebraMap L KL) = (algebraMap B (FractionRing B)).comp (algebraMap L B) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
    ext a
    simp only [RingHom.comp_apply]
    rw [hLKL, hφι, hLB]
    exact congrArg (fun f => f a) hφ₁
  
  have hθunit : ∀ N : ℕ, IsUnit (((Ideal.Quotient.mk (Q''.baseIdeal ^ N)).comp (algebraMap A' L)) (g * g₁)) :=
    fun N => hunitL _ N le_rfl
  let θ : ∀ N : ℕ, B →+* L ⧸ Q''.baseIdeal ^ N := fun N => IsLocalization.Away.lift (g * g₁) (hθunit N)
  have hθA : ∀ N (a : A'), θ N (algebraMap A' B a) = Ideal.Quotient.mk _ (algebraMap A' L a) := fun N a =>
    IsLocalization.Away.lift_eq _ (hθunit N) a
  have hθL : ∀ N (l : L), θ N (algebraMap L B l) = Ideal.Quotient.mk _ l := by
    intro N
    have : (θ N).comp (algebraMap L B) = Ideal.Quotient.mk _ := by
      refine IsLocalization.ringHom_ext (Submonoid.powers g) ?_
      ext a
      simp only [RingHom.comp_apply]
      rw [hLB, hθA]
    exact fun l => congrArg (fun f => f l) this
  have hθ0 : ∀ N, ∀ a ∈ QB.baseIdeal ^ N, θ N a = 0 := by
    intro N a ha
    rw [hIB, ← Ideal.map_pow] at ha
    have hle : (IS' ^ N).map (algebraMap A' B) ≤ RingHom.ker (θ N) := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, hθA, Ideal.Quotient.eq_zero_iff_mem, hQ''b, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hx
    exact hle ha
  
  have hleLB : Q''.baseIdeal ≤ QB.baseIdeal.comap (algebraMap L B) := Ideal.map_le_iff_le_comap.1 hILB.le
  have hβbij : Function.Bijective (Ideal.quotientMap QB.baseIdeal (algebraMap L B) hleLB) := by
    constructor
    · refine Ideal.quotientMap_injective' ?_
      intro x hx
      rw [Ideal.mem_comap] at hx
      have h0 := hθ0 1 _ (by rw [pow_one]; exact hx)
      rw [hθL, Ideal.Quotient.eq_zero_iff_mem, pow_one] at h0
      exact h0
    · intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨l, hl⟩ := jets_exists_sub_mem_of_isUnit (R := A') (L := L) (B := B) (g * g₁) Q''.baseIdeal
        QB.baseIdeal hILB.le (hunitL _ 1 (by rw [pow_one])) b
      refine ⟨Ideal.Quotient.mk _ l, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      rw [← QB.baseIdeal.neg_mem_iff, neg_sub]; exact hl
  let β : L ⧸ Q''.baseIdeal ≃+* B ⧸ QB.baseIdeal := RingEquiv.ofBijective _ hβbij
  have hβ : ∀ l : L, β (Ideal.Quotient.mk _ l) = Ideal.Quotient.mk _ (algebraMap L B l) := fun l => by
    show Ideal.quotientMap QB.baseIdeal (algebraMap L B) hleLB (Ideal.Quotient.mk _ l) = _
    exact Ideal.quotientMap_mk
  let ψ := powerSubringEquiv (k := k) p Q''.baseIdeal QB.baseIdeal e β
  obtain ⟨κB, hκB⟩ := exists_frobenius_power_lift k p B QB.baseIdeal e m hIBP.isRadical hme
  have hκ : ∀ c, κB (ψ c) = Ideal.Quotient.mk _ (algebraMap L B (quotientLift _ (κL c))) := by
    intro c
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mem_frobeniusImage k p Q''.baseIdeal e c c.2
    have hc : c = ⟨_, pow_mem_frobeniusPowerSubalgebra k Q''.baseIdeal (p ^ e) a⟩ := Subtype.ext ha
    have hψc : ψ c = ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) (algebraMap L B a)⟩ := by
      apply Subtype.ext
      rw [coe_powerSubringEquiv_apply, ha, map_pow, hβ]
    have hκc : κL c = Ideal.Quotient.mk _ (a ^ p ^ e) := by rw [hc]; exact hκL a
    have hz := (quotient_mk_lift (Q''.baseIdeal ^ m) (κL c)).trans hκc
    rw [Ideal.Quotient.eq] at hz
    have hz' := Ideal.mem_map_of_mem (algebraMap L B) hz
    rw [Ideal.map_pow, hILB, map_sub, map_pow] at hz'
    rw [hψc, hκB, Ideal.Quotient.eq, ← (QB.baseIdeal ^ m).neg_mem_iff, neg_sub]
    exact hz'
  have hM₁ : ∀ ν, ∀ y ∈ Q'.piece ν, φ₁ y ∈ QB.piece ν := fun ν y hy =>
    map_mem_gradedPiece_of_rees φ₁ hφ₁ hQ' hQB' hy
  have hM : ∀ ν, ∀ x ∈ Q''.piece ν, φ x ∈ QB.piece ν := by
    intro ν x hx
    refine Submodule.span_induction (p := fun x _ => φ x ∈ QB.piece ν) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y, hy, rfl⟩; rw [hφι]; exact hM₁ ν y hy
    · rw [map_zero]; exact (QB.piece ν).zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro l x _ hx; rw [fractionMap_smul φ hφ l x]; exact (QB.piece ν).smul_mem _ hx
  obtain ⟨Φ, hΦ⟩ := rees_baseChange_smooth k A' K' B (FractionRing B) φ₁ hφ₁ (c.map (algebraMap A A')) IS' Q' QB
    hQ' hQB'
  have hspan : ∀ ν, ∀ x' ∈ QB.piece ν, ∃ x ∈ Q''.piece ν, x' - φ x ∈ QB.baseIdeal ^ m • QB.piece ν := by
    intro ν x' hx'
    have hspan1 := mem_span_image_of_mem φ₁ Q' QB Φ hΦ hx'
    refine Submodule.span_induction (p := fun z _ => ∃ x ∈ Q''.piece ν, z - φ x ∈ QB.baseIdeal ^ m • QB.piece ν)
      ?_ ?_ ?_ ?_ hspan1
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨algebraMap K' KL y, Submodule.subset_span ⟨y, hy, rfl⟩, by rw [hφι, sub_self]; exact zero_mem _⟩
    · exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact zero_mem _⟩
    · rintro z₁ z₂ _ _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
      exact ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [map_add, add_sub_add_comm]; exact add_mem h₁ h₂⟩
    · rintro b z hz ⟨x, hx, h⟩
      obtain ⟨l, hl⟩ := jets_exists_sub_mem_of_isUnit (R := A') (L := L) (B := B) (g * g₁) (Q''.baseIdeal ^ m)
        (QB.baseIdeal ^ m) (le_of_eq (by rw [Ideal.map_pow, hILB])) (hunitL _ m le_rfl) b
      have hzB : z ∈ QB.piece ν := (Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact hM₁ ν y hy)) hz
      refine ⟨l • x, Submodule.smul_mem _ l hx, ?_⟩
      rw [fractionMap_smul φ hφ l x]
      have hsplit : b • z - algebraMap L B l • φ x = (b - algebraMap L B l) • z + algebraMap L B l • (z - φ x) := by
        rw [sub_smul, smul_sub]; abel
      rw [hsplit]
      exact add_mem (Submodule.smul_mem_smul hl hzB) (Submodule.smul_mem _ _ h)
  have hι : ∀ (a : A') (z : K'), algebraMap K' KL (a • z) = algebraMap A' L a • algebraMap K' KL z := by
    intro a z; rw [Algebra.smul_def, Algebra.smul_def, map_mul, hLKL]
  have hinj : ∀ ν, ∀ x ∈ Q''.piece ν, φ x ∈ QB.baseIdeal ^ m • QB.piece ν → x ∈ Q''.baseIdeal ^ m • Q''.piece ν := by
    intro ν x hx hφx
    obtain ⟨n, y, hy, hxy⟩ := exists_pow_smul_eq_of_mem_span_image g (algebraMap K' KL) hι (Q'.piece ν) hx
    have h1 : φ₁ y ∈ QB.baseIdeal ^ m • QB.piece ν := by
      rw [← hφι, ← hxy, fractionMap_smul φ hφ]; exact Submodule.smul_mem _ _ hφx
    have h2 := map_mem_pow_smul_span_of_mem φ₁ Q' QB Φ hΦ (algebraMap K' KL) hι Q''.baseIdeal m (θ m) (hθ0 m)
      (hθA m) ν y hy h1
    rw [← hxy] at h2
    obtain ⟨u, hu'⟩ : IsUnit (algebraMap A' L (g ^ n)) := by rw [map_pow]; exact hgL.pow n
    have hx' : x = (↑u⁻¹ : L) • (algebraMap A' L (g ^ n) • x) := by rw [← hu', smul_smul, Units.inv_mul, one_smul]
    rw [hx']; exact Submodule.smul_mem _ _ h2
  have hJB := isJetOf_transport (k := k) φ hφ Q'' QB hILB.le (p ^ e) m κL κB ψ hκ hM hspan hinj J w hJ
  
  have hρval : ((algebraMap A' B).comp ((r : A ⧸ IS →+* A').comp μ)) (g * g₁) =
      algebraMap A' B g₁ * algebraMap A' B g₁ := by
    simp only [RingHom.comp_apply, map_mul, AlgHom.coe_toRingHom, hg₁, hr]
  have hρunit : IsUnit (((algebraMap A' B).comp ((r : A ⧸ IS →+* A').comp μ)) (g * g₁)) := by
    rw [hρval]; exact hg₁B.mul hg₁B
  let ρ : B →+* B := IsLocalization.Away.lift (g * g₁) hρunit
  have hρA : ∀ a : A', ρ (algebraMap A' B a) = algebraMap A' B (r (μ a)) := fun a =>
    IsLocalization.Away.lift_eq _ hρunit a
  have hρk : ∀ x, ρ (algebraMap k B x) = algebraMap k B x := by
    intro x
    have h1 : μ (algebraMap k A' x) = algebraMap k (A ⧸ IS) x := by
      rw [IsScalarTower.algebraMap_apply k A A', hμ, Ideal.Quotient.mk_algebraMap]
    rw [IsScalarTower.algebraMap_apply k A' B, hρA, h1, AlgHom.commutes]
  have hρI : ∀ x ∈ QB.baseIdeal, ρ x = 0 := by
    intro x hx
    rw [hIB] at hx
    have hle : IS'.map (algebraMap A' B) ≤ RingHom.ker ρ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, hρA, (hmemIS' a).1 ha, map_zero, map_zero]
    exact hle hx
  have hρ : ∀ x, ρ x - x ∈ QB.baseIdeal := by
    have hcomp : (Ideal.Quotient.mk QB.baseIdeal).comp ρ = Ideal.Quotient.mk QB.baseIdeal := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (g * g₁)) ?_
      ext a
      simp only [RingHom.comp_apply]
      rw [hρA, Ideal.Quotient.eq, ← map_sub, hIB]
      exact Ideal.mem_map_of_mem _ ((hmemIS' _).2 (by rw [map_sub, hr, sub_self]))
    intro x
    rw [← Ideal.Quotient.eq]
    exact congrArg (fun f => f x) hcomp
  obtain ⟨σ, hσ⟩ := exists_powerSubring_section_lift (k := k) p QB.baseIdeal e m hme ρ hρk hρI hρ κB hκB
  
  have hqm := quotientMap_localizationAway_etale (g * g₁) IS' hgg QB.baseIdeal hIB
  have hαE : (αk : A ⧸ IS →+* A' ⧸ IS').Etale := RingHom.Etale.of_bijective hαbij
  have heq : (MvPolynomial.aeval fun i => Ideal.Quotient.mk QB.baseIdeal (ab (t i)) :
        MvPolynomial (Fin d) k →ₐ[k] B ⧸ QB.baseIdeal).toRingHom =
      (Ideal.quotientMap QB.baseIdeal (algebraMap A' B)
          (show IS' ≤ QB.baseIdeal.comap (algebraMap A' B) by rw [hIB]; exact Ideal.le_comap_map)).comp
        ((αk : A ⧸ IS →+* A' ⧸ IS').comp
          (MvPolynomial.aeval fun i => Ideal.Quotient.mk IS (t i) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        MvPolynomial.aeval_C, AlgHom.commutes]
      show _ = Ideal.quotientMap _ _ _ (Ideal.Quotient.mk IS' (algebraMap k A' x))
      rw [Ideal.quotientMap_mk, ← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        MvPolynomial.aeval_X, hαk, Ideal.quotientMap_mk]
      rfl
  have hetB : (MvPolynomial.aeval fun i => Ideal.Quotient.mk QB.baseIdeal (ab (t i)) :
      MvPolynomial (Fin d) k →ₐ[k] B ⧸ QB.baseIdeal).toRingHom.Etale := by
    rw [heq]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ het hαE) hqm
  have h9 := etale_aeval_frobeniusPowerSubalgebra k p B QB.baseIdeal d (fun i => ab (t i)) e hetB
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A') inferInstance inferInstance
  haveI : IsReduced B := isReduced_of_etale (A := A')
  haveI : IsDomain (B ⧸ QB.baseIdeal) := Ideal.Quotient.isDomain _
  refine ⟨inferInstance, J.map ψ.toRingHom, κB, fun i => φ (w i), piece, σ,
    fun i => ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) (ab (t i))⟩, φ₁.comp φ₀, ?_, hJB, ?_, hJb,
    normalBirees_fg k B (FractionRing B) _ _ QB hQB, hIBP.isRadical, hκB, hσ, h9, hetB, fun i => rfl, hpiece, ?_⟩
  · rw [RingHom.comp_assoc, hφ₀, ← RingHom.comp_assoc, hφ₁]; rfl
  · show QB.IsPresentedInDegree J.degreeBound
    rw [hJb]
    exact presented_of_map φ₁ Q' QB Φ hΦ hφ₁ (fun ν x hx => hM₁ ν x hx) n₁ hpres
  · intro i
    have h := congrArg φ (hwe i)
    rw [map_mul, hφι] at h
    exact h

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
