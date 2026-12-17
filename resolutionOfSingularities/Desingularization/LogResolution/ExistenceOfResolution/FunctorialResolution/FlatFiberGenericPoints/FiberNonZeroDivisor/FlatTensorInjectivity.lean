import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.FlatTensorInjectivity
open TensorProduct

universe u

section

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A']

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.lTensor_smul_eq {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (t : A') (x : A' ⊗[A] M) : f.lTensor A' (t • x) = t • f.lTensor A' x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

variable (p : Ideal A) [p.IsPrime]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.eq_zero_of_one_tmul_mul_eq_zero [IsReduced (p.ResidueField ⊗[A] A')] (t : A')
    (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q)
    (w : p.ResidueField ⊗[A] A') (hw : ((1 : p.ResidueField) ⊗ₜ[A] t) * w = 0) : w = 0 := by
  by_contra hne
  have hrad : w ∉ (⊥ : Ideal (p.ResidueField ⊗[A] A')).radical := by
    rintro ⟨n, hn⟩
    exact hne (IsReduced.eq_zero w ⟨n, by simpa using hn⟩)
  rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf] at hrad
  push Not at hrad
  obtain ⟨P, hP, hwP⟩ := hrad
  have hPp : Ideal.IsPrime P := hP.1.1
  have hu : (1 : p.ResidueField) ⊗ₜ[A] t ∈ P := by
    have h0 : ((1 : p.ResidueField) ⊗ₜ[A] t) * w ∈ P := by rw [hw]; exact P.zero_mem
    exact (hPp.mem_or_mem h0).resolve_right hwP
  let pp : PrimeSpectrum A := ⟨p, inferInstance⟩
  let e := PrimeSpectrum.preimageOrderIsoFiber A A' pp
  let P' : PrimeSpectrum (pp.asIdeal.Fiber A') := ⟨P, hPp⟩
  let Q0 := e.symm P'
  have hQ0 : Q0.1.asIdeal =
      Ideal.comap (Algebra.TensorProduct.includeRight : A' →ₐ[A] p.ResidueField ⊗[A] A').toRingHom P := rfl
  have htQ0 : t ∈ Q0.1.asIdeal := by rw [hQ0]; simpa using hu
  have hQ0c : Q0.1.asIdeal.comap (algebraMap A A') = p :=
    congrArg PrimeSpectrum.asIdeal Q0.2
  have hpQ0 : p.map (algebraMap A A') ≤ Q0.1.asIdeal := by
    rw [Ideal.map_le_iff_le_comap, hQ0c]
  obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le hpQ0
  have hQprime : Ideal.IsPrime Q := hQ.1.1
  have hQc : Q.comap (algebraMap A A') = p := by
    refine le_antisymm ?_ ?_
    · rw [← hQ0c]; exact Ideal.comap_mono hQle
    · exact Ideal.map_le_iff_le_comap.mp hQ.1.2
  let Qf : (PrimeSpectrum.comap (algebraMap A A') ⁻¹' {pp}) :=
    ⟨⟨Q, hQprime⟩, by ext1; exact hQc⟩
  have hle : Qf ≤ Q0 := hQle
  have h1 : e Qf ≤ P' := by simpa [Q0] using e.monotone hle
  have h2 : P ≤ (e Qf).asIdeal := hP.2 ⟨(e Qf).2, bot_le⟩ h1
  have h3 : Q0 ≤ Qf := by
    show e.symm P' ≤ Qf
    rw [OrderIso.symm_apply_le]; exact h2
  exact ht Q hQ (h3 htQ0)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.smul_injective_of_residueField_module (V : Type u) [AddCommGroup V] [Module A V] [Module p.ResidueField V]
    [IsScalarTower A p.ResidueField V] [IsReduced (p.ResidueField ⊗[A] A')] (t : A')
    (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q)
    (x : A' ⊗[A] V) (hx : t • x = 0) : x = 0 := by
  let e1 := TensorProduct.AlgebraTensorModule.cancelBaseChange A p.ResidueField p.ResidueField V A'
  let e2 := TensorProduct.comm A V A'
  let g := (LinearMap.mulLeft p.ResidueField ((1 : p.ResidueField) ⊗ₜ[A] t)).lTensor V
  have hg : Function.Injective g := by
    apply Module.Flat.lTensor_preserves_injective_linearMap
    intro w w' h
    have h' : ((1 : p.ResidueField) ⊗ₜ[A] t) * (w - w') = 0 := by
      simp only [LinearMap.mulLeft_apply] at h
      rw [mul_sub, h, sub_self]
    exact sub_eq_zero.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.eq_zero_of_one_tmul_mul_eq_zero p t ht _ h')
  have key : ∀ y, e2 (e1 (g y)) = t • e2 (e1 y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul m w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul c a =>
        simp [g, e1, e2, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
      | add w w' hw hw' =>
        simp only [TensorProduct.tmul_add, map_add] at hw hw' ⊢
        rw [hw, hw', smul_add]
    | add y y' hy hy' =>
      simp only [map_add] at hy hy' ⊢
      rw [hy, hy', smul_add]
  obtain ⟨y, rfl⟩ : ∃ y, e2 (e1 y) = x := ⟨e1.symm (e2.symm x), by simp⟩
  have hgy : g y = 0 := by
    have : e2 (e1 (g y)) = 0 := by rw [key, hx]
    simpa using this
  have : y = 0 := hg (by rw [hgy, map_zero])
  simp [this]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.smul_injective_of_annihilated (M : Type u) [AddCommGroup M] [Module A M] (hp : ∀ a ∈ p, ∀ m : M, a • m = 0)
    (hS : ∀ s ∉ p, Function.Bijective (fun m : M => s • m)) [IsReduced (p.ResidueField ⊗[A] A')]
    (t : A') (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q)
    (x : A' ⊗[A] M) (hx : t • x = 0) : x = 0 := by
  have hloc : IsLocalizedModule p.primeCompl (LinearMap.id : M →ₗ[A] M) :=
    { map_units := fun s => (Module.End.isUnit_iff _).mpr (by
        exact hS s.1 s.2)
      surj := fun y => ⟨⟨y, 1⟩, by simp⟩
      exists_of_eq := fun {x₁ x₂} h => ⟨1, by simpa using h⟩ }
  let eM : LocalizedModule p.primeCompl M ≃ₗ[A] M := IsLocalizedModule.iso p.primeCompl LinearMap.id
  have htors : Module.IsTorsionBySet (Localization.AtPrime p) (LocalizedModule p.primeCompl M)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p) : Set (Localization.AtPrime p)) := by
    intro n r
    obtain ⟨r, hr⟩ := r
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl r
    have ha : a ∈ p := by
      simpa using (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime p) p a s).mp hr
    induction n using LocalizedModule.induction_on with
    | h m s' =>
      show IsLocalization.mk' (Localization.AtPrime p) a s • LocalizedModule.mk m s' = 0
      rw [← Localization.mk_eq_mk'_apply, LocalizedModule.mk_smul_mk, hp a ha m, LocalizedModule.zero_mk]
  let _ : Module p.ResidueField (LocalizedModule p.primeCompl M) := htors.module
  have : IsScalarTower A p.ResidueField (LocalizedModule p.primeCompl M) := by
    refine IsScalarTower.of_algebraMap_smul fun a n => ?_
    rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField]
    exact (Module.IsTorsionBySet.mk_smul htors (algebraMap A (Localization.AtPrime p) a) n).trans
      (algebraMap_smul (Localization.AtPrime p) a n)
  let x' := eM.symm.toLinearMap.lTensor A' x
  have hx' : t • x' = 0 := by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.lTensor_smul_eq, hx, map_zero]
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.smul_injective_of_residueField_module p (LocalizedModule p.primeCompl M) t ht x' hx'
  have : x = eM.toLinearMap.lTensor A' x' := by
    simp only [x', ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    simp
  rw [this, h0, map_zero]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.smul_injective_of_pow_annihilated [Module.Flat A A'] [IsReduced (p.ResidueField ⊗[A] A')] (t : A')
    (ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q) :
    ∀ (N : ℕ) (M : Type u) [AddCommGroup M] [Module A M], (∀ a ∈ p ^ N, ∀ m : M, a • m = 0) →
      (∀ s ∉ p, Function.Bijective (fun m : M => s • m)) → ∀ x : A' ⊗[A] M, t • x = 0 → x = 0 := by
  intro N
  induction N with
  | zero =>
    rintro M _ _ hN - x -
    have hM : ∀ m : M, m = 0 := fun m => by simpa using hN 1 (by simp) m
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a m => rw [hM m, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  | succ N ih =>
    intro M _ _ hN hS x hx
    let M1 : Submodule A M := p ^ N • ⊤
    have hpre : ∀ y ∈ M1, ∀ s ∉ p, ∀ m : M, s • m = y → m ∈ M1 := by
      intro y hy s hs
      refine Submodule.smul_induction_on (p := fun y => ∀ m : M, s • m = y → m ∈ M1) hy ?_ ?_
      · intro b hb n _ m hm
        obtain ⟨n0, rfl⟩ := (hS s hs).2 n
        have : m = b • n0 := (hS s hs).1 (by
          show s • m = s • b • n0
          rw [hm]; exact smul_comm b s n0)
        rw [this]; exact Submodule.smul_mem_smul hb trivial
      · intro y1 y2 h1 h2 m hm
        obtain ⟨m1, hm1⟩ := (hS s hs).2 y1
        obtain ⟨m2, hm2⟩ := (hS s hs).2 y2
        have : m = m1 + m2 := (hS s hs).1 (by
          show s • m = s • (m1 + m2)
          rw [smul_add, hm]; exact (congrArg₂ (· + ·) hm1 hm2).symm)
        rw [this]; exact M1.add_mem (h1 m1 hm1) (h2 m2 hm2)
    have hM1 : ∀ a ∈ p, ∀ y : M1, a • y = 0 := by
      intro a ha y
      obtain ⟨y, hy⟩ := y
      apply Subtype.ext
      show a • y = 0
      refine Submodule.smul_induction_on (p := fun y => a • y = 0) hy ?_ ?_
      · intro b hb n _
        rw [smul_smul]
        exact hN _ (by rw [pow_succ']; exact Ideal.mul_mem_mul ha hb) n
      · intro y1 y2 h1 h2
        rw [smul_add, h1, h2, add_zero]
    have hS1 : ∀ s ∉ p, Function.Bijective (fun y : M1 => s • y) := by
      intro s hs
      refine ⟨fun y1 y2 h => Subtype.ext ((hS s hs).1 (congrArg Subtype.val h)), fun y => ?_⟩
      obtain ⟨m, hm⟩ := (hS s hs).2 y.1
      exact ⟨⟨m, hpre y.1 y.2 s hs m hm⟩, Subtype.ext hm⟩
    have hM2 : ∀ a ∈ p ^ N, ∀ q : M ⧸ M1, a • q = 0 := by
      intro a ha q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective M1 q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul ha trivial
    have hS2 : ∀ s ∉ p, Function.Bijective (fun q : M ⧸ M1 => s • q) := by
      intro s hs
      constructor
      · intro q1 q2 h
        obtain ⟨m1, rfl⟩ := Submodule.Quotient.mk_surjective M1 q1
        obtain ⟨m2, rfl⟩ := Submodule.Quotient.mk_surjective M1 q2
        simp only [← Submodule.Quotient.mk_smul] at h
        rw [Submodule.Quotient.eq] at h ⊢
        exact hpre _ h s hs _ (smul_sub s m1 m2)
      · intro q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective M1 q
        obtain ⟨m0, hm0⟩ := (hS s hs).2 m
        refine ⟨Submodule.Quotient.mk m0, ?_⟩
        simp only [← Submodule.Quotient.mk_smul]
        exact congrArg _ hm0
    have hex := lTensor_exact A' (LinearMap.exact_subtype_mkQ M1) (Submodule.mkQ_surjective M1)
    have hinj : Function.Injective (M1.subtype.lTensor A') :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hy : M1.mkQ.lTensor A' x = 0 :=
      ih (M ⧸ M1) hM2 hS2 _ (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.lTensor_smul_eq, hx, map_zero])
    obtain ⟨z, rfl⟩ := (hex _).mp hy
    have hz : t • z = 0 := hinj (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.lTensor_smul_eq, hx, map_zero])
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.smul_injective_of_annihilated p M1 hM1 hS1 t ht z hz, map_zero]

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_tensor_eq_zero_of_locally_zero_at_minimal_primes : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatTensorEqZeroOfLocallyZeroAtMinimalPrimes := by
  intro A A' M _ _ _ _ _ _ _ p _ N hN hS hred x hx
  let J : Ideal A' := LinearMap.ker (LinearMap.toSpanSingleton A' (A' ⊗[A] M) x)
  have hJ : ∀ s, s ∈ J ↔ s • x = 0 := fun s => by simp [J]
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing A' (p.map (algebraMap A A'))
  have hprime : ∀ Q ∈ hfin.toFinset, Q ≠ ⊥ → Q ≠ ⊥ → Ideal.IsPrime (id Q) :=
    fun Q hQ _ _ => ((Set.Finite.mem_toFinset hfin).mp hQ).1.1
  have hnot : ¬ ∃ Q ∈ hfin.toFinset, J ≤ id Q := by
    rintro ⟨Q, hQ, hJQ⟩
    rw [Set.Finite.mem_toFinset] at hQ
    obtain ⟨s, hsQ, hs⟩ := hx Q hQ
    exact hsQ (hJQ ((hJ s).mpr hs))
  have h := mt (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥ hprime).mp hnot
  rw [Set.not_subset] at h
  obtain ⟨t, htJ, htU⟩ := h
  have ht : ∀ Q ∈ (p.map (algebraMap A A')).minimalPrimes, t ∉ Q := fun Q hQ htQ =>
    htU (Set.mem_biUnion (x := Q) (by simpa using hQ) htQ)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.smul_injective_of_pow_annihilated p t ht N M hN hS x ((hJ t).mp htJ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.FlatTensorInjectivity
