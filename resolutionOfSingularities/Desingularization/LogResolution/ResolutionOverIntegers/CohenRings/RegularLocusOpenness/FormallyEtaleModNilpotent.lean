import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Mathlib.RingTheory.Smooth.Quotient
import Mathlib.RingTheory.Smooth.Kaehler
import Mathlib.RingTheory.Etale.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.NilpotentLifting

theorem comap_ker_eq_sup_of_ker_eq_map {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra S S'] [Algebra R S']
    [IsScalarTower R S S'] [IsScalarTower R R' S']
    (h₁ : Function.Surjective (algebraMap R S))
    (h₂ : RingHom.ker (algebraMap S S') = (RingHom.ker (algebraMap R R')).map (algebraMap R S)) :
    (RingHom.ker (algebraMap R' S')).comap (algebraMap R R') =
      RingHom.ker (algebraMap R R') ⊔ RingHom.ker (algebraMap R S) := by
  ext x
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  constructor
  · intro hx
    have hx' : algebraMap R S x ∈ RingHom.ker (algebraMap S S') := by
      rw [RingHom.mem_ker, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R R' S', hx]
    rw [h₂, Ideal.mem_map_iff_of_surjective _ h₁] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, by ring⟩
    rw [RingHom.mem_ker, map_sub, hyx, sub_self]
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [RingHom.mem_ker] at hy hz
    rw [map_add, map_add, hy, map_zero, zero_add, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R S S', hz, map_zero]

theorem formallySmooth_of_nilpotent_kernel_of_flat {k R S R' S' : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R' S'] [Algebra S S'] [Algebra R S']
    [IsScalarTower R S S'] [IsScalarTower R R' S']
    [Algebra k R] [Algebra k S] [IsScalarTower k R S] [Module.Flat k S]
    (I0 : Ideal k) (hI0 : IsNilpotent I0)
    (h₁ : Function.Surjective (algebraMap R R')) (h₂ : Function.Surjective (algebraMap S S'))
    (h₃ : RingHom.ker (algebraMap R R') = I0.map (algebraMap k R))
    (h₄ : RingHom.ker (algebraMap S S') = (RingHom.ker (algebraMap R R')).map (algebraMap R S))
    (h₅ : Algebra.FormallySmooth R' S') : Algebra.FormallySmooth R S := by
  classical
  have hsurj' : Function.Surjective (MvPolynomial.aeval (R := R') (fun s : S => algebraMap S S' s)) := by
    intro s'
    obtain ⟨s, rfl⟩ := h₂ s'
    exact ⟨MvPolynomial.X s, by simp⟩
  let ψ : MvPolynomial S R →ₐ[R] S := MvPolynomial.aeval (fun s : S => s)
  have hψsurj : Function.Surjective ψ := fun s => ⟨MvPolynomial.X s, by simp [ψ]⟩
  let ψ' : MvPolynomial S R' →ₐ[R'] S' := MvPolynomial.aeval (fun s : S => algebraMap S S' s)
  let E := Algebra.Extension.ofSurjective ψ hψsurj
  let E' := Algebra.Extension.ofSurjective ψ' hsurj'
  let φ : E.Hom E' := Algebra.Extension.Hom.mk (MvPolynomial.map (algebraMap R R'))
    (fun x => by
      show MvPolynomial.map (algebraMap R R') (MvPolynomial.C x) = MvPolynomial.C (algebraMap R R' x)
      rw [MvPolynomial.map_C])
    (fun x => by
      show ψ' (MvPolynomial.map (algebraMap R R') x) = algebraMap S S' (ψ x)
      induction x using MvPolynomial.induction_on with
      | C a => simp [ψ, ψ', ← IsScalarTower.algebraMap_apply]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p s hp =>
        simp only [map_mul, hp, MvPolynomial.map_X, ψ, ψ', MvPolynomial.aeval_X])
  have : Algebra.FormallySmooth R E.Ring := inferInstanceAs (Algebra.FormallySmooth R (MvPolynomial S R))
  have : Algebra.FormallySmooth R' E'.Ring := inferInstanceAs (Algebra.FormallySmooth R' (MvPolynomial S R'))
  have : Module.Projective S E.CotangentSpace := inferInstance
  obtain ⟨l', hl'⟩ := (E'.formallySmooth_iff_split_injection).mp h₅
  rw [E.formallySmooth_iff_split_injection]
  let α := Algebra.Extension.Cotangent.map φ
  let β := Algebra.Extension.CotangentSpace.map φ
  have hEker : ∀ x : MvPolynomial S R, x ∈ E.ker ↔ ψ x = 0 := fun x => Iff.rfl
  let 𝔎 : Ideal (MvPolynomial S R) := (RingHom.ker (algebraMap R R')).map MvPolynomial.C
  let J : Ideal (MvPolynomial S R) := RingHom.ker (ψ : MvPolynomial S R →+* S)
  have hJE : ∀ w : MvPolynomial S R, w ∈ J → w ∈ E.ker := fun w hw => (hEker w).mpr hw
  have hEJ : ∀ w : MvPolynomial S R, w ∈ E.ker → w ∈ J := fun w hw => (hEker w).mp hw
  have hφsurj : Function.Surjective φ.toRingHom := MvPolynomial.map_surjective _ h₁
  have kerφ : ∀ x : E.Ring, φ.toRingHom x = 0 ↔ x ∈ 𝔎 := by
    intro x
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (x ∈ ·) (MvPolynomial.ker_map (σ := S) (algebraMap R R')))
  have hmap𝔎 : 𝔎.map (ψ : MvPolynomial S R →+* S) = (RingHom.ker (algebraMap R R')).map (algebraMap R S) := by
    simp only [𝔎]
    rw [Ideal.map_map]
    congr 1
    ext r
    simp [ψ]
  have hJ' : E'.ker = E.ker.map φ.toRingHom := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := hφsurj y
      have hx : ψ x ∈ RingHom.ker (algebraMap S S') := by
        rw [RingHom.mem_ker]
        have h0 := φ.algebraMap_toRingHom x
        have hy0 : algebraMap E'.Ring S' (φ.toRingHom x) = 0 := hy
        rw [hy0] at h0
        exact h0.symm
      rw [h₄, ← hmap𝔎, Ideal.mem_map_iff_of_surjective (ψ : MvPolynomial S R →+* S) hψsurj] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      let z' : E.Ring := z
      have hz0 : φ.toRingHom z' = 0 := (kerφ z).mpr hz
      have hxz : x - z' ∈ E.ker := by
        exact (hEker (x - z')).mpr ((map_sub ψ x z').trans (sub_eq_zero.mpr hzx.symm))
      refine (Ideal.mem_map_iff_of_surjective _ hφsurj).mpr ⟨x - z', hxz, ?_⟩
      rw [map_sub, hz0, sub_zero]
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      show algebraMap E'.Ring S' (φ.toRingHom x) = 0
      rw [φ.algebraMap_toRingHom]
      have hx' : algebraMap E.Ring S x = 0 := hx
      rw [hx', map_zero]
  have hαsurj : Function.Surjective α := by
    intro y'
    obtain ⟨x', rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y'
    have hx' : (x' : E'.Ring) ∈ E.ker.map φ.toRingHom := hJ' ▸ x'.2
    rw [Ideal.mem_map_iff_of_surjective _ hφsurj] at hx'
    obtain ⟨x, hx, hxx⟩ := hx'
    refine ⟨Algebra.Extension.Cotangent.mk ⟨x, hx⟩, ?_⟩
    rw [Algebra.Extension.Cotangent.map_mk]
    congr 1
    exact Subtype.ext hxx
  obtain ⟨l₀, hl₀⟩ := Module.projective_lifting_property α ((l'.restrictScalars S) ∘ₗ β) hαsurj
  let e : Module.End S E.Cotangent := l₀ ∘ₗ E.cotangentComplex - LinearMap.id
  have hαe : ∀ y, α (e y) = 0 := by
    intro y
    have h1 := LinearMap.congr_fun hl₀ (E.cotangentComplex y)
    have h2 := LinearMap.congr_fun hl' (α y)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.id_coe, id_eq] at h1 h2
    simp only [e, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
      map_sub, h1, β, Algebra.Extension.CotangentSpace.map_cotangentComplex]
    exact sub_eq_zero.mpr h2
  let 𝔍 : Ideal S := 𝔎.map (ψ : MvPolynomial S R →+* S)
  have hkey : ∀ w : MvPolynomial S R, w ∈ J → w ∈ 𝔎 →
      ∃ h : w ∈ E.ker, Algebra.Extension.Cotangent.mk (⟨w, h⟩ : E.ker) ∈ 𝔍 • (⊤ : Submodule S E.Cotangent) := by
    let f : MvPolynomial S R →ₗ[k] S := (ψ.restrictScalars k).toLinearMap
    have hfsurj : Function.Surjective f := fun s => ⟨MvPolynomial.X s, by simp [f, ψ]⟩
    have hfl := LinearMap.ker_inf_smul_top_eq_smul_of_flat I0 f hfsurj
    have hk𝔎 : ∀ c ∈ I0, algebraMap k (MvPolynomial S R) c ∈ 𝔎 := by
      intro c hc
      rw [IsScalarTower.algebraMap_apply k R (MvPolynomial S R), MvPolynomial.algebraMap_eq]
      apply Ideal.mem_map_of_mem
      rw [h₃]
      exact Ideal.mem_map_of_mem _ hc
    intro w hwJ hw𝔎
    have hwf : w ∈ LinearMap.ker f := hwJ
    have hwI : w ∈ I0 • (⊤ : Submodule k (MvPolynomial S R)) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
        IsScalarTower.algebraMap_eq k R (MvPolynomial S R), MvPolynomial.algebraMap_eq, ← Ideal.map_map, ← h₃]
      exact hw𝔎
    have hw : w ∈ I0 • LinearMap.ker f := by
      rw [← hfl]
      exact ⟨hwf, hwI⟩
    have hsmul : ∀ r ∈ I0, ∀ n ∈ LinearMap.ker f, ∃ h : r • n ∈ E.ker,
        Algebra.Extension.Cotangent.mk (⟨r • n, h⟩ : E.ker) ∈ 𝔍 • (⊤ : Submodule S E.Cotangent) := by
      intro r hr n hn
      have hnE : n ∈ E.ker := hJE n hn
      have hrn : r • n ∈ E.ker := by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ hnE
      refine ⟨hrn, ?_⟩
      let c : E.Ring := algebraMap k (MvPolynomial S R) r
      have e1 : (⟨r • n, hrn⟩ : E.ker) = c • (⟨n, hnE⟩ : E.ker) :=
        Subtype.ext (Algebra.smul_def r n)
      rw [e1, map_smul, ← algebraMap_smul S c]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem (ψ : MvPolynomial S R →+* S) (hk𝔎 r hr))
        Submodule.mem_top
    have hadd : ∀ x y : MvPolynomial S R,
        (∃ h : x ∈ E.ker, Algebra.Extension.Cotangent.mk (⟨x, h⟩ : E.ker) ∈ 𝔍 • (⊤ : Submodule S E.Cotangent)) →
        (∃ h : y ∈ E.ker, Algebra.Extension.Cotangent.mk (⟨y, h⟩ : E.ker) ∈ 𝔍 • (⊤ : Submodule S E.Cotangent)) →
        ∃ h : x + y ∈ E.ker,
          Algebra.Extension.Cotangent.mk (⟨x + y, h⟩ : E.ker) ∈ 𝔍 • (⊤ : Submodule S E.Cotangent) := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      refine ⟨add_mem hx hy, ?_⟩
      have e2 : (⟨x + y, add_mem hx hy⟩ : E.ker) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e2, map_add]
      exact add_mem hx' hy'
    exact Submodule.smul_induction_on hw hsmul hadd
  have hker : ∀ y, α y = 0 → y ∈ 𝔍 • (⊤ : Submodule S E.Cotangent) := by
    intro y hy
    obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective y
    have h1 : φ.toRingHom x ∈ E'.ker ^ 2 := by
      have hv := congrArg Algebra.Extension.Cotangent.val hy
      rw [Algebra.Extension.Cotangent.map_mk, Algebra.Extension.Cotangent.val_mk,
        Algebra.Extension.Cotangent.val_zero, Ideal.toCotangent_eq_zero] at hv
      exact hv
    rw [hJ', ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ hφsurj] at h1
    obtain ⟨z, hz, hzx⟩ := h1
    have hzJ : z ∈ E.ker := Ideal.pow_le_self two_ne_zero hz
    have hxz𝔎 : (x : E.Ring) - z ∈ 𝔎 := by
      rw [← kerφ, map_sub, hzx, sub_self]
    obtain ⟨hxzE, hmem⟩ := hkey _ (hEJ _ (sub_mem x.2 hzJ)) hxz𝔎
    have hmk : Algebra.Extension.Cotangent.mk x =
        Algebra.Extension.Cotangent.mk (⟨(x : E.Ring) - z, hxzE⟩ : E.ker) := by
      rw [← sub_eq_zero, ← map_sub]
      apply Algebra.Extension.Cotangent.ext
      rw [Algebra.Extension.Cotangent.val_mk, Algebra.Extension.Cotangent.val_zero, Ideal.toCotangent_eq_zero]
      simpa using hz
    rw [hmk]
    exact hmem
  have hnil𝔍 : ∃ n : ℕ, 𝔍 ^ n = ⊥ := by
    obtain ⟨n, hn⟩ := hI0
    refine ⟨n, ?_⟩
    simp only [𝔍, 𝔎]
    have a1 : (Ideal.map (MvPolynomial.C : R →+* MvPolynomial S R) (Ideal.map (algebraMap k R) I0)) ^ n = ⊥ := by
      rw [← Ideal.map_pow, ← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.map_bot]
    rw [h₃, ← Ideal.map_pow]
    exact (congrArg (Ideal.map (ψ : MvPolynomial S R →+* S)) a1).trans Ideal.map_bot
  have hpow : ∀ (m : ℕ) (y : E.Cotangent), (e ^ m) y ∈ 𝔍 ^ m • (⊤ : Submodule S E.Cotangent) := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [show e ^ (m + 1) = e * e ^ m from pow_succ' e m, Module.End.mul_apply, pow_succ 𝔍 m,
        Submodule.mul_smul]
      have hm : e ((e ^ m) y) ∈ Submodule.map e (𝔍 ^ m • (⊤ : Submodule S E.Cotangent)) :=
        Submodule.mem_map_of_mem (ih y)
      rw [Submodule.map_smul''] at hm
      refine Submodule.smul_mono le_rfl ?_ hm
      rintro _ ⟨z, -, rfl⟩
      exact hker _ (hαe z)
  have hnil : IsNilpotent e := by
    obtain ⟨n, hn⟩ := hnil𝔍
    refine ⟨n, LinearMap.ext fun y => ?_⟩
    have := hpow n y
    rw [hn, Submodule.bot_smul] at this
    simpa using this
  have hu : IsUnit (l₀ ∘ₗ E.cotangentComplex) := by
    have h1e : 1 + e = l₀ ∘ₗ E.cotangentComplex := by
      rw [add_comm]
      exact sub_add_cancel _ _
    rw [← h1e]
    exact hnil.isUnit_one_add
  refine ⟨(↑(hu.unit⁻¹) : Module.End S E.Cotangent) ∘ₗ l₀, ?_⟩
  rw [LinearMap.comp_assoc]
  change (↑(hu.unit⁻¹) : Module.End S E.Cotangent) * hu.unit = 1
  exact Units.inv_mul _

theorem formallyUnramified_of_quotient_of_isNilpotent {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) (hp : IsNilpotent p)
    [Algebra.FormallyUnramified (A ⧸ p) (B ⧸ p.map (algebraMap A B))] :
    Algebra.FormallyUnramified A B := by
  have : Algebra.FormallyUnramified A (B ⧸ p.map (algebraMap A B)) :=
    Algebra.FormallyUnramified.comp A (A ⧸ p) _
  set q : Ideal B := p.map (algebraMap A B) with hq
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange A B (B ⧸ q)
    Ideal.Quotient.mk_surjective
  have hzero : ∀ x ∈ RingHom.ker (algebraMap B (B ⧸ q)),
      (1 : B ⧸ q) ⊗ₜ[B] KaehlerDifferential.D A B x = 0 := by
    intro x hx
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, hq, Ideal.map] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      simp
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, TensorProduct.tmul_add, hy, hz, add_zero]
    | smul c y hy h =>
      rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul, h,
        smul_zero, zero_add, ← TensorProduct.smul_tmul]
      have hy0 : y • (1 : B ⧸ q) = 0 := by
        rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, hq,
          Ideal.map]
        exact hy
      rw [hy0, TensorProduct.zero_tmul]
  have key : ∀ z : TensorProduct B (B ⧸ q) (Ω[B⁄A]), z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := (hex z).mp (Subsingleton.elim _ _)
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ w
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    exact hzero x x.2
  have htop : q • (⊤ : Submodule B Ω[B⁄A]) = ⊤ := by
    rw [eq_top_iff]
    intro m _
    rw [← Submodule.Quotient.mk_eq_zero, ← (TensorProduct.quotTensorEquivQuotSMul Ω[B⁄A] q).apply_symm_apply
      (Submodule.Quotient.mk m), key ((TensorProduct.quotTensorEquivQuotSMul Ω[B⁄A] q).symm _), map_zero]
  have hpow : ∀ n : ℕ, q ^ n • (⊤ : Submodule B Ω[B⁄A]) = ⊤ := by
    intro n
    induction n with
    | zero => rw [pow_zero, Submodule.one_smul]
    | succ n ih => rw [pow_succ, Submodule.mul_smul, htop, ih]
  obtain ⟨n, hn⟩ := hp
  have hqn : q ^ n = ⊥ := by rw [hq, ← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]
  have hbot : (⊤ : Submodule B Ω[B⁄A]) = ⊥ := by rw [← hpow n, hqn, Submodule.bot_smul]
  exact ⟨(Submodule.subsingleton_iff B).mp (subsingleton_of_bot_eq_top hbot.symm)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.NilpotentLifting

theorem Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, v, w} : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FormallyEtaleOfFormallyEtaleModNilpotent.{u, v, w} := by
  intro k A B _ _ _ _ _ _ _ I hI _ hB hE
  rw [Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth] at hE ⊢
  obtain ⟨hU, hS⟩ := hE
  have hIA : IsNilpotent (I.map (algebraMap k A)) := by
    obtain ⟨n, hn⟩ := hI
    exact ⟨n, by rw [← Ideal.map_pow, hn]; exact Ideal.map_bot⟩
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.NilpotentLifting.formallyUnramified_of_quotient_of_isNilpotent _ hIA, ?_⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.NilpotentLifting.formallySmooth_of_nilpotent_kernel_of_flat (R' := A ⧸ I.map (algebraMap k A))
    (S' := B ⧸ (I.map (algebraMap k A)).map (algebraMap A B)) I hI
    Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective ?_ ?_ hS
  · rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  · rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker, Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
