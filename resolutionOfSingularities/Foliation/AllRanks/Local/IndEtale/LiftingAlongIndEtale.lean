import Foliation.AllRanks.Local.Slicing.SliceChartKummerGaloisLift
namespace Foliation.AllRanks.Local.IndEtale end Foliation.AllRanks.Local.IndEtale

universe u

open IsLocalRing Polynomial TensorProduct

namespace Foliation.AllRanks.Local.IndEtale

section Uniq

variable {S A B : Type*} [CommRing S] [CommRing A] [CommRing B] [IsLocalRing B] [Algebra S A] [Algebra S B]

theorem algHom_ext_of_residue_formallyUnramified [Algebra.FormallyUnramified S A] [Algebra.EssFiniteType S A]
    (φ₁ φ₂ : A →ₐ[S] B) (h : ∀ a, residue B (φ₁ a) = residue B (φ₂ a)) : φ₁ = φ₂ := by
  obtain ⟨t, ht1, ht2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := S) (S := A)).1 inferInstance
  let Φ : A ⊗[S] A →ₐ[S] B := Algebra.TensorProduct.lift φ₁ φ₂ (fun _ _ => Commute.all _ _)
  have hres : ∀ x : A ⊗[S] A, residue B (Φ x) = residue B (φ₁ (Algebra.TensorProduct.lmul' S x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Φ, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lmul'_apply_tmul, _root_.map_mul]
      rw [h b]
    | add x y hx hy => simp only [_root_.map_add, hx, hy]
  have hu : IsUnit (Φ t) := by
    rw [← residue_ne_zero_iff_isUnit, hres, ht2, _root_.map_one, _root_.map_one]
    exact one_ne_zero
  ext a
  have h0 := congrArg Φ (ht1 a)
  simp only [Φ, _root_.map_mul, _root_.map_sub, Algebra.TensorProduct.lift_tmul, _root_.map_one, one_mul, mul_one, _root_.map_zero] at h0
  have := (hu.mul_left_eq_zero).1 h0
  exact (sub_eq_zero.1 this).symm

end Uniq

section Exist

variable {S E B : Type*} [CommRing S] [CommRing E] [CommRing B] [HenselianLocalRing B] [Algebra S E] [Algebra S B]
  [Algebra.Etale S E] (q : Ideal E) [q.IsPrime]

theorem exists_lift_of_residue_etale (χ : Localization.AtPrime q →ₐ[S] ResidueField B) :
    ∃ φ : Localization.AtPrime q →ₐ[S] B, ∀ a, residue B (φ a) = χ a := by
  obtain ⟨f, hfq, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := S) q
  let P : StandardEtalePresentation S (Localization.Away f) := hstd.nonempty_standardEtalePresentation.some
  let resA : B →ₐ[S] ResidueField B := IsScalarTower.toAlgHom S B (ResidueField B)
  have resA_apply : ∀ b, resA b = residue B b := fun b => by
    simp [resA, IsLocalRing.ResidueField.algebraMap_eq]
  let χ0 : E →ₐ[S] ResidueField B := χ.comp (IsScalarTower.toAlgHom S E (Localization.AtPrime q))
  have hunit : ∀ s ∈ q.primeCompl, IsUnit (χ0 s) := fun s hs =>
    (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl)).map χ
  have hf : IsUnit (χ0 f) := hunit f hfq
  let χf : Localization.Away f →ₐ[S] ResidueField B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := χ0) (by
      rintro ⟨_, n, rfl⟩
      simpa using hf.pow n)
  have hχf : ∀ s : E, χf (algebraMap E (Localization.Away f) s) = χ0 s := fun s => by
    simp [χf, IsLocalization.lift_eq]
  let xb : ResidueField B := χf P.x
  have hxb : P.HasMap xb := P.hasMap.map χf
  obtain ⟨a₀, ha₀⟩ := residue_surjective xb
  have key : ∀ (p : S[X]) (b : B), residue B (eval b (p.map (algebraMap S B))) = aeval (residue B b) p := by
    intro p b
    rw [eval_map_algebraMap, ← resA_apply, ← resA_apply, aeval_algHom_apply]
  have h1 : eval a₀ (P.f.map (algebraMap S B)) ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff, key, ha₀]
    exact hxb.1
  have h2 : IsUnit ((P.f.map (algebraMap S B)).derivative.eval a₀) := by
    rw [← residue_ne_zero_iff_isUnit, derivative_map, key, ha₀]
    exact (hxb.isUnit_derivative_f).ne_zero
  obtain ⟨b, hbroot, hb⟩ := HenselianLocalRing.is_henselian _ (P.monic_f.map (algebraMap S B)) a₀ h1 h2
  have hbres : residue B b = xb := by
    rw [← ha₀, ← sub_eq_zero, ← _root_.map_sub, residue_eq_zero_iff]
    exact hb
  have hbmap : P.HasMap b := by
    refine ⟨?_, ?_⟩
    · have := hbroot
      rw [IsRoot, eval_map_algebraMap] at this
      exact this
    · rw [← residue_ne_zero_iff_isUnit, ← eval_map_algebraMap, key, hbres]
      exact hxb.2.ne_zero
  let φf : Localization.Away f →ₐ[S] B := (P.lift b hbmap).comp P.equivRing.toAlgHom
  have hφf : resA.comp φf = χf := by
    apply P.hom_ext
    have e1 : P.equivRing P.x = P.X := P.equivRing_x
    show resA (P.lift b hbmap (P.equivRing P.x)) = χf P.x
    rw [e1, StandardEtalePair.lift_X, resA_apply, hbres]
  let φ0 : E →ₐ[S] B := φf.comp (IsScalarTower.toAlgHom S E (Localization.Away f))
  have hφ0 : ∀ s, residue B (φ0 s) = χ0 s := fun s => by
    rw [← resA_apply, ← hχf]
    exact congrArg (fun F : Localization.Away f →ₐ[S] ResidueField B => F (algebraMap E _ s)) hφf
  have hunit0 : ∀ y : q.primeCompl, IsUnit (φ0 y) := fun y => by
    rw [← residue_ne_zero_iff_isUnit, hφ0]
    exact (hunit y y.2).ne_zero
  let φ : Localization.AtPrime q →ₐ[S] B := IsLocalization.liftAlgHom (M := q.primeCompl) (f := φ0) hunit0
  refine ⟨φ, fun a => ?_⟩
  have hext : (residue B).comp φ.toRingHom = χ.toRingHom := by
    apply IsLocalization.ringHom_ext q.primeCompl
    ext s
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, IsLocalization.coe_liftAlgHom,
      IsLocalization.lift_eq]
    rw [hφ0]
    rfl
  exact congrArg (fun F : Localization.AtPrime q →+* ResidueField B => F a) hext

end Exist

section Pieces

variable {S T B : Type u} [CommRing S] [CommRing T] [CommRing B] [Algebra S T] [Algebra S B]

theorem algHom_ext_of_residue_essentiallyEtale [IsLocalRing B] (R : Subalgebra S T) (hR : Algebra.EssentiallyEtale S R) (ψa ψb : R →ₐ[S] B)
    (h : ∀ r, residue B (ψa r) = residue B (ψb r)) : ψa = ψb := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := hR
  have hc := algHom_ext_of_residue_formallyUnramified (S := S) (A := Localization.AtPrime q) (B := B) (ψa.comp e.toAlgHom) (ψb.comp e.toAlgHom)
    (fun a => h _)
  ext r
  have := congrArg (fun F : Localization.AtPrime q →ₐ[S] B => F (e.symm r)) hc
  simpa using this

theorem exists_lift_of_residue_essentiallyEtale [IsLocalRing T] [HenselianLocalRing B] (R : Subalgebra S T) (hR : Algebra.EssentiallyEtale S R)
    (j : ResidueField T →+* ResidueField B)
    (hj : ∀ s : S, j (residue T (algebraMap S T s)) = residue B (algebraMap S B s)) :
    ∃ ψ : R →ₐ[S] B, ∀ r, residue B (ψ r) = j (residue T (r : T)) := by
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := hR
  let ι : Localization.AtPrime q →ₐ[S] T := R.val.comp e.toAlgHom
  let χ : Localization.AtPrime q →ₐ[S] ResidueField B :=
    { toRingHom := j.comp ((residue T).comp ι.toRingHom)
      commutes' := fun s => by
        show j (residue T (ι (algebraMap S _ s))) = algebraMap S (ResidueField B) s
        rw [ι.commutes, hj s, IsScalarTower.algebraMap_apply S B (ResidueField B),
          IsLocalRing.ResidueField.algebraMap_eq] }
  obtain ⟨φ, hφ⟩ := exists_lift_of_residue_etale (S := S) (E := E) (B := B) q χ
  refine ⟨φ.comp e.symm.toAlgHom, fun r => ?_⟩
  have := hφ (e.symm r)
  show residue B (φ (e.symm r)) = _
  rw [this]
  show j (residue T (R.val (e (e.symm r)))) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

end Pieces

end Foliation.AllRanks.Local.IndEtale

namespace Foliation.AllRanks.Local.Slicing

open IndEtale

theorem _root_.Foliation.AllRanks.Local.IndEtale.lift_unique_of_residue_local : IndEtaleLiftingUnique.{u} := by
  intro S T B _ _ _ _ _ _ _ _ hT ψ₁ ψ₂ _ _ hres
  obtain ⟨_, ι, Rα, _, hcov, hR⟩ := hT
  ext t
  obtain ⟨i, hi⟩ := hcov t
  have := algHom_ext_of_residue_essentiallyEtale (Rα i) (hR i).2 (ψ₁.comp (Rα i).val) (ψ₂.comp (Rα i).val) (fun r => hres r)
  exact congrArg (fun F : Rα i →ₐ[S] B => F ⟨t, hi⟩) this

theorem _root_.Foliation.AllRanks.Local.IndEtale.existsUnique_lift_indEtale_henselian : IndEtaleLifting.{u} := by
  intro S T B _ _ _ _ _ _ _ _ hSB hT j hj
  have hT' := hT
  obtain ⟨_, ι, Rα, hdir, hcov, hR⟩ := hT
  choose ψi hψi using fun i => exists_lift_of_residue_essentiallyEtale (Rα i) (hR i).2 j hj
  have hf : ∀ (i k : ι) (h : Rα i ≤ Rα k), ψi i = (ψi k).comp (Subalgebra.inclusion h) := by
    intro i k h
    apply algHom_ext_of_residue_essentiallyEtale (Rα i) (hR i).2
    intro r
    rw [hψi i r, AlgHom.comp_apply, hψi k]
    rfl
  have hle : (⊤ : Subalgebra S T) ≤ iSup Rα := by
    intro t _
    obtain ⟨i, hi⟩ := hcov t
    exact (le_iSup Rα i) hi
  have : Nonempty ι := ⟨(hcov 0).choose⟩
  let ψ0 := Subalgebra.iSupLift Rα hdir ψi hf ⊤ hle
  let ψ : T →ₐ[S] B := ψ0.comp (Subalgebra.topEquiv (R := S) (A := T)).symm.toAlgHom
  have hval : ∀ i t (hi : t ∈ Rα i), ψ t = ψi i ⟨t, hi⟩ := by
    intro i t hi
    show ψ0 ⟨t, trivial⟩ = _
    exact Subalgebra.iSupLift_mk (hT := hle) Rα (⟨t, hi⟩ : Rα i) Algebra.mem_top
  have hres : ∀ t, residue B (ψ t) = j (residue T t) := by
    intro t
    obtain ⟨i, hi⟩ := hcov t
    rw [hval i t hi, hψi i]
  have hloc : IsLocalHom (ψ : T →+* B) := by
    refine ⟨fun t ht => ?_⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at ht ⊢
    intro h0
    apply ht
    change residue B (ψ t) = 0
    rw [hres, h0, _root_.map_zero]
  refine ⟨ψ, ⟨hloc, hres⟩, fun ψ' hψ' => ?_⟩
  exact lift_unique_of_residue_local S T B hT' ψ' ψ hψ'.1 hloc (fun t => by rw [hψ'.2, hres])

theorem _root_.Foliation.AllRanks.Local.IndEtale.injective_of_indEtale_of_injective_base (k : Type u) [Field k] [CharZero k] : IndEtaleMapInjective k := by
  intro EH _ _ S T hST hind B _ _ ψ hinj
  letI : Algebra S T := (Subalgebra.inclusion hST).toRingHom.toAlgebra
  obtain ⟨_, hL⟩ := hind
  obtain ⟨_, ι, Rα, _, hcov, hR⟩ := hL
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨i, hi⟩ := hcov t
  obtain ⟨E, _, _, hE, q, _, ⟨e⟩⟩ := (hR i).2
  let θ : Localization.AtPrime q →+* B := ψ.comp ((Rα i).val.comp e.toAlgHom).toRingHom
  have : IsDomain (Rα i) := inferInstance
  have : IsDomain (Localization.AtPrime q) := e.toMulEquiv.isDomain
  have : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
  have : (⊥ : Ideal (Localization.AtPrime q)).IsPrime := Ideal.isPrime_bot
  have halg : ∀ s : S, θ (algebraMap S (Localization.AtPrime q) s) = ψ (Subalgebra.inclusion hST s) := by
    intro s
    simp only [θ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      AlgHom.commutes]
    rfl
  have hunder : (⊥ : Ideal (Localization.AtPrime q)).under S = (RingHom.ker θ).under S := by
    ext s
    simp only [Ideal.mem_comap, Ideal.mem_bot, RingHom.mem_ker]
    constructor
    · intro h0; rw [h0, _root_.map_zero]
    · intro h0
      rw [halg] at h0
      have hs : s = 0 := hinj (by simpa using h0)
      rw [hs, _root_.map_zero]
  have hker := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := S) (⊥ : Ideal (Localization.AtPrime q))
    (RingHom.ker θ) bot_le hunder
  have hθ : θ (e.symm ⟨t, hi⟩) = 0 := by
    change ψ ((Rα i).val (e (e.symm ⟨t, hi⟩))) = 0
    rw [AlgEquiv.apply_symm_apply]
    exact ht
  have h1 : e.symm ⟨t, hi⟩ ∈ RingHom.ker θ := hθ
  rw [← hker, Ideal.mem_bot] at h1
  have h2 : (⟨t, hi⟩ : Rα i) = 0 := by
    rw [← e.apply_symm_apply ⟨t, hi⟩, h1, _root_.map_zero]
  exact congrArg Subtype.val h2

end Foliation.AllRanks.Local.Slicing
