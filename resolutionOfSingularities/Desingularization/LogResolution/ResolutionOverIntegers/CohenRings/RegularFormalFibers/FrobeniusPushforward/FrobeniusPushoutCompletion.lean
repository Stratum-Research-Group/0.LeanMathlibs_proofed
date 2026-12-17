import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.RelativeFrobenius
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness TensorProduct Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
variable {p : ℕ} [hp : Fact p.Prime]

theorem mem_smul_top_pi_iff {C : Type u} [CommRing C] {ι : Type u} [Fintype ι] (J : Ideal C) (x : ι → C) :
    x ∈ J • (⊤ : Submodule C (ι → C)) ↔ ∀ i, x i ∈ J := by
  classical
  constructor
  · intro hx i
    refine Submodule.smul_induction_on hx (fun r hr y _ => J.mul_mem_right _ hr) fun a b ha hb => J.add_mem ha hb
  · intro h
    rw [pi_eq_sum_univ x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

theorem isPrecomplete_pi {C : Type u} [CommRing C] {ι : Type u} [Fintype ι] (I : Ideal C) [h : IsPrecomplete I C] :
    IsPrecomplete I (ι → C) := ⟨fun f hf => by
  have : ∀ i, ∃ L : C, ∀ n, f n i ≡ L [SMOD (I ^ n • ⊤ : Submodule C C)] := fun i =>
    h.prec fun {m n} hmn => by
      have := (mem_smul_top_pi_iff _ _).1 (SModEq.sub_mem.1 (hf hmn)) i
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact this
  choose L hL using this
  refine ⟨L, fun n => SModEq.sub_mem.2 ((mem_smul_top_pi_iff _ _).2 fun i => ?_)⟩
  have := SModEq.sub_mem.1 (hL i n)
  rwa [smul_eq_mul, Ideal.mul_top] at this⟩

section
variable {A C : Type u} [CommRing A] [CommRing C] [CharP A p] [CharP C p] [Algebra A C]

theorem finite_frobeniusPushforward (hF : (frobenius A p).Finite) : Module.Finite A (FrobeniusPushforward p A) := hF

theorem map_map_algebraMap_frobeniusPushforward (J : Ideal A) : (J.map (algebraMap A C)).map (algebraMap C (FrobeniusPushforward p C)) =
    (J.map (algebraMap A (FrobeniusPushforward p A))).map (frobeniusPushforwardMap p A C).toRingHom := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext a
  exact ((frobeniusPushforwardMap p A C).commutes a).symm

variable [IsLocalRing A] [IsLocalRing C] [IsNoetherianRing A] [IsNoetherianRing C]

theorem bijective_relativeFrobenius_of_faithfullyFlat (hF : (frobenius A p).Finite) [Module.FaithfullyFlat A C] [IsPrecomplete (maximalIdeal C) C]
    (hm : maximalIdeal C = (maximalIdeal A).map (algebraMap A C))
    (hd : ∀ (N : ℕ) (x : C), ∃ a : A, x - algebraMap A C a ∈ ((maximalIdeal A) ^ N).map (algebraMap A C)) :
    Function.Bijective (relativeFrobenius p A C) := by
  classical
  have := finite_frobeniusPushforward hF
  have hpow : ∀ n, maximalIdeal C ^ n = ((maximalIdeal A) ^ n).map (algebraMap A C) := fun n => by rw [hm, Ideal.map_pow]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← Submodule.mem_bot C, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := C ⊗[A] FrobeniusPushforward p A) (maximalIdeal C)
      Ideal.IsPrime.ne_top', Submodule.mem_iInf]
    intro n
    have h1 : ∀ y : C ⊗[A] FrobeniusPushforward p A, ∃ a : FrobeniusPushforward p A, y - 1 ⊗ₜ a ∈ (maximalIdeal C ^ n • ⊤ : Submodule C (C ⊗[A] FrobeniusPushforward p A)) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul c b =>
        obtain ⟨a, ha⟩ := hd n c
        refine ⟨a • b, ?_⟩
        have : c ⊗ₜ[A] b - 1 ⊗ₜ[A] (a • b) = (c - algebraMap A C a) • ((1 : C) ⊗ₜ[A] b) := by
          rw [smul_tmul', smul_eq_mul, mul_one, sub_tmul, ← smul_tmul, Algebra.algebraMap_eq_smul_one]
        rw [this, hpow]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
      | add y z hy hz =>
        obtain ⟨a, ha⟩ := hy
        obtain ⟨b, hb⟩ := hz
        exact ⟨a + b, by rw [tmul_add, add_sub_add_comm]; exact Submodule.add_mem _ ha hb⟩
    obtain ⟨a, ha⟩ := h1 x
    have h2 : relativeFrobenius p A C (x - 1 ⊗ₜ a) ∈ (maximalIdeal C ^ n • ⊤ : Submodule C (FrobeniusPushforward p C)) := by
      refine Submodule.smul_induction_on ha (fun r hr y _ => ?_) fun y z hy hz => ?_
      · rw [map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top
      · rw [map_add]; exact Submodule.add_mem _ hy hz
    have h3 : relativeFrobenius p A C (1 ⊗ₜ a) = frobeniusPushforwardMap p A C a := by simp [relativeFrobenius]
    rw [map_sub, hx, zero_sub, neg_mem_iff, h3, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hpow, map_map_algebraMap_frobeniusPushforward] at h2
    have h4 : a ∈ ((maximalIdeal A) ^ n).map (algebraMap A (FrobeniusPushforward p A)) := by
      have := Ideal.comap_map_eq_self_of_faithfullyFlat (A := A) (B := C)
        (show Ideal A from ((maximalIdeal A) ^ n).map (algebraMap A (FrobeniusPushforward p A)))
      exact this.le h2
    rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map] at h4
    have h5 : (1 : C) ⊗ₜ[A] a ∈ (maximalIdeal C ^ n • ⊤ : Submodule C (C ⊗[A] FrobeniusPushforward p A)) := by
      refine Submodule.smul_induction_on h4 (fun r hr y _ => ?_) fun y z hy hz => ?_
      · rw [tmul_smul, ← algebraMap_smul C r, hpow]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hr) Submodule.mem_top
      · rw [tmul_add]; exact Submodule.add_mem _ hy hz
    simpa using Submodule.add_mem _ ha h5
  · obtain ⟨s, hs⟩ : (⊤ : Submodule C (C ⊗[A] FrobeniusPushforward p A)).FG := Module.Finite.fg_top
    let g : (s → C) →ₗ[C] C ⊗[A] FrobeniusPushforward p A := Fintype.linearCombination C fun i : s => (i : C ⊗[A] FrobeniusPushforward p A)
    have hg : Function.Surjective g := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, Subtype.range_coe_subtype]
      exact hs
    have := isPrecomplete_pi (ι := s) (maximalIdeal C)
    have : IsHausdorff (maximalIdeal C) (FrobeniusPushforward p C) := ⟨fun x hx => by
      have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal C) Ideal.IsPrime.ne_top'
      have : (equivFrobeniusPushforward p C).symm x ∈ (⊥ : Ideal C) := by
        rw [← hb, Ideal.mem_iInf]
        intro n
        refine Submodule.smul_induction_on (SModEq.zero.1 (hx n)) (fun r hr y _ => ?_) fun y z hy hz => ?_
        · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hr _ hp.out.pos)
        · rw [map_add]; exact Ideal.add_mem _ hy hz
      exact this⟩
    have hle : (show Ideal (FrobeniusPushforward p A) from maximalIdeal A) ≤ ((maximalIdeal A).map (algebraMap A (FrobeniusPushforward p A))).radical :=
      fun a ha => ⟨p, Ideal.mem_map_of_mem (algebraMap A (FrobeniusPushforward p A)) (show ((equivFrobeniusPushforward p A).symm a) ∈ maximalIdeal A from ha)⟩
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle (show (maximalIdeal A).FG from IsNoetherian.noetherian _)
    have hsurj : Function.Surjective ((relativeFrobenius p A C).toLinearMap ∘ₗ g) := by
      refine surjective_of_mkQ_comp_surjective (I := maximalIdeal C) fun y => ?_
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨a, ha⟩ := hd N ((equivFrobeniusPushforward p C).symm y)
      obtain ⟨w, hw⟩ := hg (1 ⊗ₜ equivFrobeniusPushforward p A a)
      refine ⟨w, ?_⟩
      simp only [LinearMap.comp_apply, hw, AlgHom.toLinearMap_apply, relativeFrobenius_tmul, one_pow, one_mul, Submodule.mkQ_apply]
      rw [eq_comm, Submodule.Quotient.eq, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hm, map_map_algebraMap_frobeniusPushforward]
      exact Ideal.map_mono (f := (frobeniusPushforwardMap p A C).toRingHom) hN ha
    exact Function.Surjective.of_comp hsurj

end

theorem isFrobeniusPushout_localCompletion {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CharP A p] [CharP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A) p]
    (hF : (frobenius A p).Finite) : IsFrobeniusPushout p A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalCompletion A) := by
  have := (completionIsNoetherianComplete A).1
  have := LocalResolutionPropertyOfCompletion.faithfullyFlat_localCompletion (A := A)
  exact (isFrobeniusPushout_iff_bijective_relativeFrobenius p A _).2 (bijective_relativeFrobenius_of_faithfullyFlat hF AdicCompletion.maximalIdeal_eq_map fun N x => LocalResolutionPropertyOfCompletion.exists_sub_mem_map_maximalIdeal_pow N x)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness
