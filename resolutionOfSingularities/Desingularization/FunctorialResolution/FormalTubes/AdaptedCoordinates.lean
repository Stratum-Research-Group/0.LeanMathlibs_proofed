import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.AdaptedCoordinatesAtPoint
universe u

open TensorProduct

namespace Desingularization.FunctorialResolution.FormalTubes

theorem adaptedCoordinates : ExistsAdaptedCoordinatesNearPoint.{u} := by
  classical
  intro R A _ _ _ t W n hW hA hAW q _ hWq
  let _ : Algebra (R ⧸ Ideal.span {t ^ n}) (A ⧸ W) := Ideal.Quotient.algebraQuotientOfLEComap hW
  have h1 : Algebra.Smooth (R ⧸ Ideal.span {t ^ n}) (A ⧸ W) := hAW
  have : IsScalarTower R (R ⧸ Ideal.span {t ^ n}) (A ⧸ W) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FinitePresentation R (R ⧸ Ideal.span {t ^ n}) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  have : Algebra.FinitePresentation R (A ⧸ W) :=
    Algebra.FinitePresentation.trans R (R ⧸ Ideal.span {t ^ n}) (A ⧸ W)
  have hWfg : W.FG := by
    have := Algebra.FinitePresentation.ker_fG_of_surjective (Ideal.Quotient.mkₐ R W)
      (Ideal.Quotient.mkₐ_surjective R W)
    simpa using this
  obtain ⟨r, s, x, hxW, hli, hsp, hloc⟩ := adaptedCoordinatesAtPoint R A t W n hW hA hAW q hWq
  have key : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
      (∀ m : M, (1 : q.ResidueField) ⊗ₜ[A] m = 0) → ∃ g ∉ q, ∀ m : M, g • m = 0 := by
    intro M _ _ _ hM
    have hz : ∀ z : q.ResidueField ⊗[A] M, z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul c m =>
        have e : c ⊗ₜ[A] m = c • ((1 : q.ResidueField) ⊗ₜ[A] m) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e, hM m, smul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    have hsub : Subsingleton (q.ResidueField ⊗[A] M) := ⟨fun a b => by rw [hz a, hz b]⟩
    have hns : (⟨q, inferInstance⟩ : PrimeSpectrum A) ∉ Module.support A M := by
      rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
      exact not_nontrivial_iff_subsingleton.mpr hsub
    rw [Module.mem_support_iff_of_finite] at hns
    obtain ⟨g, hg, hgq⟩ := Set.not_subset.mp hns
    exact ⟨g, hgq, fun m => Module.mem_annihilator.mp hg m⟩
  set J : Ideal A := Ideal.span (x '' {i : Fin r | (i : ℕ) < s}) ⊔
    Ideal.span {(algebraMap R A) t ^ n} with hJ
  have htW : (algebraMap R A) t ^ n ∈ W := by
    have : t ^ n ∈ Ideal.comap (algebraMap R A) W := hW (Ideal.mem_span_singleton_self _)
    simpa [Ideal.mem_comap, map_pow] using this
  have hJW : J ≤ W := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact hxW i hi
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact htW
  have : Module.Finite A W := Module.Finite.iff_fg.mpr hWfg
  obtain ⟨g1, hg1q, hg1⟩ := key (W ⧸ Submodule.comap W.subtype J) (by
    have hq0 : ∀ y, y ∈ q * W → ∃ hy : y ∈ W, (1 : q.ResidueField) ⊗ₜ[A]
        (Submodule.Quotient.mk (⟨y, hy⟩ : W) : W ⧸ Submodule.comap W.subtype J) = 0 := by
      intro y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha w hw
        refine ⟨W.mul_mem_left a hw, ?_⟩
        have e : (⟨a * w, W.mul_mem_left a hw⟩ : W) = a • ⟨w, hw⟩ := rfl
        rw [e, Submodule.Quotient.mk_smul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          Ideal.algebraMap_residueField_eq_zero.mpr ha, TensorProduct.zero_tmul]
      · rintro y1 y2 ⟨h1, e1⟩ ⟨h2, e2⟩
        refine ⟨W.add_mem h1 h2, ?_⟩
        have e : (⟨y1 + y2, W.add_mem h1 h2⟩ : W) = ⟨y1, h1⟩ + ⟨y2, h2⟩ := rfl
        rw [e, Submodule.Quotient.mk_add, TensorProduct.tmul_add, e1, e2, add_zero]
    intro m
    obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨b, hbq, hb⟩ := hloc w hw
    obtain ⟨j, hj, y, hy, hjy⟩ := Submodule.mem_sup.mp hb
    obtain ⟨hyW, hy0⟩ := hq0 y hy
    have hjW : j ∈ W := hJW hj
    have hsplit : (b • ⟨w, hw⟩ : W) = ⟨j, hjW⟩ + ⟨y, hyW⟩ :=
      Subtype.ext (by simp [smul_eq_mul, hjy])
    have hj0 : (Submodule.Quotient.mk (⟨j, hjW⟩ : W) : W ⧸ Submodule.comap W.subtype J) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact hj
    have hbu : algebraMap A q.ResidueField b ≠ 0 :=
      fun h => hbq (Ideal.algebraMap_residueField_eq_zero.mp h)
    have hb0 : algebraMap A q.ResidueField b • ((1 : q.ResidueField) ⊗ₜ[A]
        (Submodule.Quotient.mk (⟨w, hw⟩ : W) : W ⧸ Submodule.comap W.subtype J)) = 0 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul, ← Submodule.Quotient.mk_smul, hsplit, Submodule.Quotient.mk_add,
        hj0, zero_add, hy0]
    exact (smul_eq_zero.mp hb0).resolve_left hbu)
  have hg1' : ∀ w ∈ W, g1 * w ∈ J := by
    intro w hw
    have := hg1 (Submodule.Quotient.mk ⟨w, hw⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at this
    simpa [smul_eq_mul] using this
  set N : Submodule A Ω[A⁄R] :=
    Submodule.span A (Set.range fun i => KaehlerDifferential.D R A (x i)) with hN
  obtain ⟨g2, hg2q, hg2⟩ := key (Ω[A⁄R] ⧸ N) (by
    intro m
    obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have hker : ⊤ ≤ LinearMap.ker (N.mkQ.baseChange q.ResidueField) := by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.baseChange_tmul, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span ⟨i, rfl⟩),
        TensorProduct.tmul_zero]
    have := hker (Submodule.mem_top (x := (1 : q.ResidueField) ⊗ₜ[A] ω))
    simpa using this)
  have hg2' : ∀ ω : Ω[A⁄R], g2 • ω ∈ N := by
    intro ω
    have := hg2 (Submodule.Quotient.mk ω)
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  obtain ⟨sec, hsec⟩ := Module.projective_def'.mp (inferInstance : Module.Projective A Ω[A⁄R])
  have hsec' : ∀ ω, Finsupp.linearCombination A id (sec ω) = ω := fun ω => LinearMap.congr_fun hsec ω
  let T : Finset Ω[A⁄R] :=
    Finset.univ.biUnion fun i : Fin r => (sec (KaehlerDifferential.D R A (x i))).support
  let V : T → (Fin r → q.ResidueField) := fun p i =>
    algebraMap A q.ResidueField (sec (KaehlerDifferential.D R A (x i)) p)
  have hcol : ∀ c : Fin r → q.ResidueField, (fun p : T => ∑ i, V p i * c i) = 0 → c = 0 := by
    intro c hc
    have hrep : ∀ i, (1 : q.ResidueField) ⊗ₜ[A] KaehlerDifferential.D R A (x i) =
        ∑ p ∈ T, algebraMap A q.ResidueField (sec (KaehlerDifferential.D R A (x i)) p) •
          ((1 : q.ResidueField) ⊗ₜ[A] p) := by
      intro i
      conv_lhs => rw [← hsec' (KaehlerDifferential.D R A (x i))]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i : Fin r => (sec (KaehlerDifferential.D R A (x i))).support)
          (Finset.mem_univ i)) _ (by simp), TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [id, TensorProduct.tmul_smul, algebraMap_smul]
    have hsum : ∑ i, c i • ((1 : q.ResidueField) ⊗ₜ[A] KaehlerDifferential.D R A (x i)) = 0 := by
      simp_rw [hrep, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [← Finset.sum_smul]
      have h0 := congr_fun hc ⟨p, hp⟩
      simp only [Pi.zero_apply, V] at h0
      rw [show ∑ i, c i * algebraMap A q.ResidueField (sec (KaehlerDifferential.D R A (x i)) p) = 0 by
        rw [← h0]; exact Finset.sum_congr rfl (fun i _ => mul_comm _ _), zero_smul]
    funext i
    exact Fintype.linearIndependent_iff.mp hli c hsum i
  have hrows : Submodule.span q.ResidueField (Set.range V) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    have hc := hcol (fun i => f (fun j => if i = j then 1 else 0)) (by
      funext p
      have h0 := hfle (Submodule.subset_span ⟨p, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f (V p)] at h0
      simpa [smul_eq_mul] using h0)
    have hci : ∀ i, f (fun j => if i = j then 1 else 0) = 0 := fun i => congr_fun hc i
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    simp [hci]
  obtain ⟨ι', a, -, hspa, hlia⟩ := exists_linearIndependent' q.ResidueField V
  let bas : Module.Basis ι' q.ResidueField (Fin r → q.ResidueField) :=
    Module.Basis.mk hlia (by rw [hspa, hrows])
  let eι : ι' ≃ Fin r := bas.indexEquiv (Pi.basisFun q.ResidueField (Fin r))
  let pk : Fin r → T := fun k => a (eι.symm k)
  let M : Matrix (Fin r) (Fin r) A := fun k i => sec (KaehlerDifferential.D R A (x i)) (pk k : Ω[A⁄R])
  have hdet : M.det ∉ q := by
    intro hm
    have hli2 : LinearIndependent q.ResidueField ((algebraMap A q.ResidueField).mapMatrix M).row := by
      have e : ((algebraMap A q.ResidueField).mapMatrix M).row = (V ∘ a) ∘ eι.symm := by
        funext k i
        rfl
      rw [e]
      exact hlia.comp _ eι.symm.injective
    have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hli2
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det,
      Ideal.algebraMap_residueField_eq_zero.mpr hm] at hu
    exact not_isUnit_zero hu
  have hgq : g1 * g2 * M.det ∈ q.primeCompl :=
    q.primeCompl.mul_mem (q.primeCompl.mul_mem hg1q hg2q) hdet
  refine ⟨g1 * g2 * M.det, hgq, r, s, x, hxW, ?_, ?_⟩
  all_goals
    have hunit : IsUnit (algebraMap A (Localization.Away (g1 * g2 * M.det)) (g1 * g2 * M.det)) :=
      IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul, map_mul] at hunit
  · apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro w hw
      rw [Ideal.mem_comap]
      obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hunit)
      have h := Ideal.mem_map_of_mem (algebraMap A (Localization.Away (g1 * g2 * M.det))) (hg1' w hw)
      rw [map_mul, ← hu] at h
      have h' := Ideal.mul_mem_left _ (↑u⁻¹ : Localization.Away (g1 * g2 * M.det)) h
      rw [← mul_assoc, Units.inv_mul, one_mul] at h'
      exact h'
    · exact Ideal.map_mono hJW
  · have : Algebra.FormallyEtale A (Localization.Away (g1 * g2 * M.det)) :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (g1 * g2 * M.det))
    have he : ∀ (b : (Localization.Away (g1 * g2 * M.det))) (ω : Ω[A⁄R]),
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (Localization.Away (g1 * g2 * M.det)) (b ⊗ₜ[A] ω) =
          b • KaehlerDifferential.map R R A (Localization.Away (g1 * g2 * M.det)) ω := by
      intro b ω
      exact KaehlerDifferential.mapBaseChange_tmul R A (Localization.Away (g1 * g2 * M.det)) b ω
    let ψ : (Fin r → (Localization.Away (g1 * g2 * M.det))) →ₗ[(Localization.Away (g1 * g2 * M.det))] (Localization.Away (g1 * g2 * M.det)) ⊗[A] Ω[A⁄R] :=
      Fintype.linearCombination (Localization.Away (g1 * g2 * M.det)) (fun i => (1 : (Localization.Away (g1 * g2 * M.det))) ⊗ₜ[A] KaehlerDifferential.D R A (x i))
    have hall : ∀ z : (Localization.Away (g1 * g2 * M.det)) ⊗[A] Ω[A⁄R], z ∈ Submodule.span (Localization.Away (g1 * g2 * M.det))
        (Set.range fun i => (1 : (Localization.Away (g1 * g2 * M.det))) ⊗ₜ[A] KaehlerDifferential.D R A (x i)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul b ω =>
        have e1 : (b ⊗ₜ[A] ω : (Localization.Away (g1 * g2 * M.det)) ⊗[A] Ω[A⁄R]) = b • ((1 : (Localization.Away (g1 * g2 * M.det))) ⊗ₜ[A] ω) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e1]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp (hg2' ω)
        obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hunit)
        have e2 : ∑ i, algebraMap A (Localization.Away (g1 * g2 * M.det)) (c i) • ((1 : (Localization.Away (g1 * g2 * M.det))) ⊗ₜ[A] KaehlerDifferential.D R A (x i)) =
            (u : (Localization.Away (g1 * g2 * M.det))) • ((1 : (Localization.Away (g1 * g2 * M.det))) ⊗ₜ[A] ω) := by
          rw [hu, algebraMap_smul, ← TensorProduct.tmul_smul, ← hc, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [algebraMap_smul, TensorProduct.tmul_smul]
        have e3 : (1 : (Localization.Away (g1 * g2 * M.det))) ⊗ₜ[A] ω = (↑u⁻¹ : (Localization.Away (g1 * g2 * M.det))) •
            ∑ i, algebraMap A (Localization.Away (g1 * g2 * M.det)) (c i) • ((1 : (Localization.Away (g1 * g2 * M.det))) ⊗ₜ[A] KaehlerDifferential.D R A (x i)) := by
          rw [e2, smul_smul, Units.inv_mul, one_smul]
        rw [e3]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      | add z1 z2 h1 h2 => exact add_mem h1 h2
    have hsurj : Function.Surjective ψ := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff]
      exact fun z _ => hall z
    have hinj : Function.Injective ψ := by
      refine (injective_iff_map_eq_zero ψ).mpr fun c hc => ?_
      have hrow : ∀ k, ∑ i, algebraMap A (Localization.Away (g1 * g2 * M.det)) (M k i) * c i = 0 := by
        intro k
        let L : (Localization.Away (g1 * g2 * M.det)) ⊗[A] Ω[A⁄R] →ₗ[(Localization.Away (g1 * g2 * M.det))] (Localization.Away (g1 * g2 * M.det)) := LinearMap.liftBaseChange (Localization.Away (g1 * g2 * M.det))
          ((Algebra.linearMap A (Localization.Away (g1 * g2 * M.det))) ∘ₗ (Finsupp.lapply (pk k : Ω[A⁄R])) ∘ₗ sec)
        have h0 := congrArg L hc
        rw [map_zero, Fintype.linearCombination_apply, map_sum] at h0
        rw [← h0]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul, LinearMap.liftBaseChange_tmul]
        simp only [LinearMap.comp_apply, Finsupp.lapply_apply, Algebra.linearMap_apply, smul_eq_mul,
          one_mul]
        exact mul_comm _ _
      have hdetB : IsUnit ((algebraMap A (Localization.Away (g1 * g2 * M.det))).mapMatrix M).det := by
        rw [← RingHom.map_det]
        exact isUnit_of_mul_isUnit_right hunit
      have hmv : Matrix.mulVec ((algebraMap A (Localization.Away (g1 * g2 * M.det))).mapMatrix M) c = 0 := by
        funext k
        simpa [Matrix.mulVec, dotProduct] using hrow k
      calc c = Matrix.mulVec ((algebraMap A (Localization.Away (g1 * g2 * M.det))).mapMatrix M)⁻¹ (Matrix.mulVec ((algebraMap A (Localization.Away (g1 * g2 * M.det))).mapMatrix M) c) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    let Φ : (Fin r → (Localization.Away (g1 * g2 * M.det))) →ₗ[(Localization.Away (g1 * g2 * M.det))] Ω[(Localization.Away (g1 * g2 * M.det))⁄R] :=
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (Localization.Away (g1 * g2 * M.det))).toLinearMap ∘ₗ ψ
    have hΦ : Function.Bijective Φ :=
      ⟨(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (Localization.Away (g1 * g2 * M.det))).injective.comp hinj,
        (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A (Localization.Away (g1 * g2 * M.det))).surjective.comp hsurj⟩
    refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective Φ hΦ).symm, fun i => ?_⟩
    simp only [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply]
    simp [Φ, ψ, Fintype.linearCombination_apply, Pi.single_apply, he, KaehlerDifferential.map_D]

end Desingularization.FunctorialResolution.FormalTubes
