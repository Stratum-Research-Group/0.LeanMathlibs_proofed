import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.StatementDefinitionsSupplement
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.ReducedGenericFiber

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']

lemma lTensor_smul' {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (t : A') (x : A' ⊗[A] M) : f.lTensor A' (t • x) = t • f.lTensor A' x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [TensorProduct.smul_tmul']
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]

variable (p : Ideal A) [p.IsPrime]

lemma eq_zero_of_mul_fiber [IsReduced (p.ResidueField ⊗[A] A')] (t : A')
    (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q)
    (w : p.ResidueField ⊗[A] A') (hw : ((1 : p.ResidueField) ⊗ₜ[A] t) * w = 0) : w = 0 := by
  classical
  have key : ∀ P ∈ (⊥ : Ideal (p.ResidueField ⊗[A] A')).minimalPrimes, w ∈ P := by
    intro P hP
    haveI hPp : P.IsPrime := hP.1.1
    let φ := PrimeSpectrum.primesOverOrderIsoFiber A A' p
    let P' : PrimeSpectrum (p.Fiber A') := ⟨P, hPp⟩
    have hQeq : ((φ.symm P') : Ideal A') =
        P.comap (Algebra.TensorProduct.includeRight : A' →ₐ[A] p.ResidueField ⊗[A] A') :=
      PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply (q := P')
    have hQmin : ((φ.symm P') : Ideal A') ∈ (p.map (algebraMap A A')).minimalPrimes := by
      obtain ⟨hQp, hQo⟩ := (φ.symm P').2
      have hover : p = ((φ.symm P') : Ideal A').comap (algebraMap A A') := hQo.over
      refine ⟨⟨hQp, Ideal.map_le_iff_le_comap.2 hover.le⟩, ?_⟩
      rintro Q' ⟨hQ'p, hQ'le⟩ hQ'Q
      have hQ'o : Q'.LiesOver p :=
        ⟨le_antisymm (Ideal.map_le_iff_le_comap.1 hQ'le) ((Ideal.comap_mono hQ'Q).trans hover.ge)⟩
      let q' : p.primesOver A' := ⟨Q', hQ'p, hQ'o⟩
      have h1 : φ q' ≤ P' := by
        simpa using φ.monotone (show q' ≤ φ.symm P' from hQ'Q)
      have h2 : P' ≤ φ q' := hP.2 ⟨(φ q').2, bot_le⟩ h1
      have h3 : φ.symm P' ≤ q' := by simpa using φ.symm.monotone h2
      exact h3
    rw [hQeq] at hQmin
    have h1t : ((1 : p.ResidueField) ⊗ₜ[A] t) ∉ P := by
      intro h
      apply ht _ hQmin
      rw [Ideal.mem_comap, Algebra.TensorProduct.includeRight_apply]
      exact h
    have hmem : ((1 : p.ResidueField) ⊗ₜ[A] t) * w ∈ P := by rw [hw]; exact P.zero_mem
    exact (hPp.mem_or_mem hmem).resolve_left h1t
  have hnil : IsNilpotent w := by
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    intro J hJ
    haveI : Ideal.IsPrime J := hJ
    obtain ⟨P, hP, hPJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal _) ≤ J)
    exact hPJ (key P hP)
  exact hnil.eq_zero

lemma smul_injective_of_residueField_module (V : Type u) [AddCommGroup V] [Module A V] [Module p.ResidueField V]
    [IsScalarTower A p.ResidueField V] [IsReduced (p.ResidueField ⊗[A] A')] (t : A')
    (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q)
    (x : A' ⊗[A] V) (hx : t • x = 0) : x = 0 := by
  classical
  have hc : ∀ z : A' ⊗[A] p.ResidueField,
      Algebra.TensorProduct.comm A A' p.ResidueField (t • z) =
        ((1 : p.ResidueField) ⊗ₜ[A] t) * Algebra.TensorProduct.comm A A' p.ResidueField z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]
    | add z z' h h' => simp only [smul_add, map_add, mul_add, h, h']
  have aux : ∀ z : A' ⊗[A] p.ResidueField, t • z = 0 → z = 0 := by
    intro z hz
    have h0 := eq_zero_of_mul_fiber p t ht _ (by rw [← hc, hz, map_zero])
    exact (Algebra.TensorProduct.comm A A' p.ResidueField).injective (by rw [h0, map_zero])
  let b := Module.Basis.ofVectorSpace p.ResidueField V
  let e₁ : A' ⊗[A] V ≃ₗ[A'] A' ⊗[A] (_ →₀ p.ResidueField) :=
    LinearEquiv.baseChange (R := A) (A := A') (e := b.repr.restrictScalars A)
  let e₂ := TensorProduct.finsuppRight A A' A' p.ResidueField (Module.Basis.ofVectorSpaceIndex p.ResidueField V)
  have hy : t • e₂ (e₁ x) = 0 := by rw [← map_smul, ← map_smul, hx, map_zero, map_zero]
  have hy0 : e₂ (e₁ x) = 0 := by
    ext i
    exact aux _ (by simpa using congrArg (fun f => f i) hy)
  exact (e₁.trans e₂).map_eq_zero_iff.1 hy0

lemma smul_injective_of_ideal_kills (M : Type u) [AddCommGroup M] [Module A M] (hp : ∀ a ∈ p, ∀ m : M, a • m = 0)
    (hS : ∀ s ∉ p, Function.Bijective (fun m : M => s • m)) [IsReduced (p.ResidueField ⊗[A] A')]
    (t : A') (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q)
    (x : A' ⊗[A] M) (hx : t • x = 0) : x = 0 := by
  classical
  let φ : A →+* Module.End A M := algebraMap A (Module.End A M)
  have hφa : ∀ a : A, ∀ m : M, φ a m = a • m := fun a m => Module.algebraMap_end_apply A A M a m
  have hφ : ∀ y : p.primeCompl, IsUnit (φ y) := by
    intro y
    refine (Module.End.isUnit_iff _).2 ?_
    convert hS y.1 y.2 using 1
  let fS : p.primeCompl →* (Module.End A M)ˣ :=
    IsUnit.liftRight (φ.toMonoidHom.comp p.primeCompl.subtype) hφ
  let ψ₀ : Localization.AtPrime p →+* Module.End A M :=
    OreLocalization.universalHom φ fS (fun s => (IsUnit.coe_liftRight (φ.toMonoidHom.comp p.primeCompl.subtype) hφ s).symm)
  have hcomm : ∀ a : A, ψ₀ (algebraMap A (Localization.AtPrime p) a) = φ a := fun a =>
    OreLocalization.universalHom_commutes _ _ _
  have hψ₀ : ∀ z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p), ψ₀ z = 0 := by
    intro z hz
    rw [← Localization.AtPrime.map_eq_maximalIdeal] at hz
    obtain ⟨⟨a, s⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl _).1 hz
    have ha0 : φ a = 0 := by
      ext m
      rw [hφa]
      exact hp a a.2 m
    have h' : ψ₀ z * φ s = 0 := by
      have := congrArg ψ₀ h
      rw [map_mul] at this
      rw [hcomm, hcomm] at this
      rw [this, ha0]
    exact (hφ s).mul_left_eq_zero.1 h'
  let ψ : p.ResidueField →+* Module.End A M :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal (Localization.AtPrime p)) ψ₀ hψ₀
  have hψ : ∀ a : A, ψ (algebraMap A p.ResidueField a) = φ a := by
    intro a
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
    simp only [ψ, IsLocalRing.residue, Ideal.Quotient.lift_mk]
    exact hcomm a
  letI : Module p.ResidueField M := Module.compHom M ψ
  haveI : IsScalarTower A p.ResidueField M := by
    refine ⟨fun a c m => ?_⟩
    show ψ (a • c) m = a • ψ c m
    rw [Algebra.smul_def, map_mul, hψ, Module.End.mul_apply, hφa]
  exact smul_injective_of_residueField_module p M t ht x hx

lemma smul_injective_of_minimal_primes [Module.Flat A A'] [IsReduced (p.ResidueField ⊗[A] A')] (t : A')
    (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q) :
    ∀ (N : ℕ) (M : Type u) [AddCommGroup M] [Module A M], (∀ a ∈ p ^ N, ∀ m : M, a • m = 0) →
      (∀ s ∉ p, Function.Bijective (fun m : M => s • m)) → ∀ x : A' ⊗[A] M, t • x = 0 → x = 0 := by
  intro N
  induction N with
  | zero =>
    intro M _ _ hM _ x hx
    clear hx
    have hM0 : ∀ m : M, m = 0 := fun m => by simpa using hM 1 (by simp) m
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m => rw [hM0 m, TensorProduct.tmul_zero]
    | add y z hy hz => rw [hy, hz, add_zero]
  | succ N ih =>
    intro M _ _ hM hS x hx
    let K : Submodule A M :=
      { carrier := {m | ∀ a ∈ p, a • m = 0}
        add_mem' := fun {m m'} hm hm' a ha => by
          rw [smul_add, hm a ha, hm' a ha, add_zero]
        zero_mem' := fun a _ => smul_zero a
        smul_mem' := fun c m hm a ha => by
          rw [smul_comm, hm a ha, smul_zero] }
    have hmemK : ∀ m : M, m ∈ K ↔ ∀ a ∈ p, a • m = 0 := fun _ => Iff.rfl
    have hKdiv : ∀ s ∉ p, ∀ m : M, s • m ∈ K → m ∈ K := by
      intro s hs m hm a ha
      apply (hS s hs).1
      simp only
      rw [smul_comm, (hmemK _).1 hm a ha, smul_zero]
    have hKkill : ∀ a ∈ p, ∀ m : K, a • m = 0 := fun a ha m => Subtype.ext (m.2 a ha)
    have hKbij : ∀ s ∉ p, Function.Bijective (fun m : K => s • m) := by
      intro s hs
      refine ⟨fun m m' h => Subtype.ext ((hS s hs).1 (congrArg Subtype.val h)), fun m => ?_⟩
      obtain ⟨m', hm'⟩ := (hS s hs).2 m.1
      refine ⟨⟨m', hKdiv s hs m' (by simp only at hm'; rw [hm']; exact m.2)⟩, Subtype.ext ?_⟩
      exact hm'
    have hQkill : ∀ a ∈ p ^ N, ∀ q : M ⧸ K, a • q = 0 := by
      intro a ha q
      induction q using Submodule.Quotient.induction_on with
      | H m =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        intro b hb
        rw [← mul_smul]
        exact hM _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hb ha) m
    have hQbij : ∀ s ∉ p, Function.Bijective (fun q : M ⧸ K => s • q) := by
      intro s hs
      refine ⟨fun q q' h => ?_, fun q => ?_⟩
      · induction q using Submodule.Quotient.induction_on with
        | H m =>
        induction q' using Submodule.Quotient.induction_on with
        | H m' =>
        simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h ⊢
        exact hKdiv s hs _ (by rw [smul_sub]; exact h)
      · induction q using Submodule.Quotient.induction_on with
        | H m =>
        obtain ⟨m', hm'⟩ := (hS s hs).2 m
        refine ⟨Submodule.Quotient.mk m', ?_⟩
        simp only at hm' ⊢
        rw [← Submodule.Quotient.mk_smul, hm']
    have hex := lTensor_exact A' (LinearMap.exact_subtype_mkQ K) (Submodule.mkQ_surjective K)
    have hg : K.mkQ.lTensor A' x = 0 := by
      apply ih (M ⧸ K) hQkill hQbij
      rw [← lTensor_smul', hx, map_zero]
    obtain ⟨x', rfl⟩ := (hex x).1 hg
    have hx' : t • x' = 0 := by
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := A') K.subtype K.injective_subtype
      rw [lTensor_smul', hx, map_zero]
    rw [smul_injective_of_ideal_kills p K hKkill hKbij t ht x' hx', map_zero]

end Desingularization.FunctorialResolution.ReducedGenericFiber

namespace Desingularization.FunctorialResolution

open ReducedGenericFiber in
theorem tensor_eq_zero_of_reduced_generic_fiber : Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeMinimalPrimesSupport := by
  unfold Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeMinimalPrimesSupport
  intro A A' M _ _ _ _ _ _ _ p _ N hM hS hred x hx
  classical
  let I : Ideal A' := LinearMap.ker (LinearMap.toSpanSingleton A' (A' ⊗[A] M) x)
  have hI : ∀ s : A', s ∈ I ↔ s • x = 0 := fun s => by simp [I]
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A' (p.map (algebraMap A A'))
  have hnot : ¬ ((I : Set A') ⊆ ⋃ Q ∈ (hfin.toFinset : Set (Ideal A')), ((id Q : Ideal A') : Set A')) := by
    intro h
    obtain ⟨Q, hQ, hIQ⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
      (fun Q hQ _ _ => (hfin.mem_toFinset.1 hQ).1.1)).1 h
    obtain ⟨s, hsQ, hs⟩ := hx Q (hfin.mem_toFinset.1 hQ)
    exact hsQ (hIQ ((hI s).2 hs))
  obtain ⟨t, htI, htQ⟩ := Set.not_subset.1 hnot
  have ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q := fun Q hQ h =>
    htQ (Set.mem_biUnion (x := Q) (by simpa using hQ) h)
  haveI := hred
  exact ReducedGenericFiber.smul_injective_of_minimal_primes p t ht N M hM hS x ((hI t).1 htI)

end Desingularization.FunctorialResolution
