import Mathlib
import Foliation.AllRanks.Local.GoodLocus.FormalWitnessOfNonStronglyGood

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing MvPowerSeries Statement.RationalCharts Foliation.Statement

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem nonStronglyGoodHasFormalWitness : NonStronglyGoodHasFormalWitness.{u} := by
  intro k _ _ _ B _ _ _ _ TT hI ρ δ Q _ hnSG
  classical
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI hFQ : Module.Free (Localization.AtPrime Q) (localizeDerivationModule TT Q) := by
    rw [localizeDerivationModule_eq_span_localizeDerivation Q δ]; exact Module.Free.of_basis (Module.Basis.span (linearIndependent_localizeDerivation Q δ))
  haveI hFinQ : Module.Finite (Localization.AtPrime Q) (localizeDerivationModule TT Q) :=
    Module.Finite.iff_fg.2 (localizeDerivationModule_fg TT (Module.Finite.of_basis δ))
  have hinvQ : ∀ X ∈ localizeDerivationModule TT Q, ∀ Y ∈ localizeDerivationModule TT Q, ⁅X, Y⁆ ∈ localizeDerivationModule TT Q :=
    isInvolutive_localizeDerivationModule (p := Q) TT hI
  obtain ⟨s, c, r, Xb, f, u, a, γ, cv, hX, hf, hu, hE1, ha, hγ, hcv, hnil⟩ := exists_adaptedWitness_of_not_isStronglyGood (localizeDerivationModule TT Q) hinvQ hnSG
  refine ⟨s, cv, ?_⟩
  intro ψ χ hker hχ n j δt y ht hcomp hjψ hy

  set I := curveIdeal k n with hIdef
  set S := Localization.AtPrime I
  set ιR := algebraMap (MvPowerSeries (Option (Fin n)) k) S
  have hmemM : ∀ z, ιR z ∈ maximalIdeal S ↔ z ∈ I := fun z =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff S I z
  have hjI : ∀ b, j b ∈ I ↔ b ∈ Q := by
    intro b
    constructor
    · intro h
      have h' : embedTVariable k n (ψ b) ∈ I := by
        have := sub_mem h (hjψ b); rwa [sub_sub_cancel] at this
      exact (hker b).1 (eq_zero_of_embedTVariable_mem_curveIdeal h')
    · intro h
      have := hjψ b; rwa [(hker b).2 h, map_zero, sub_zero] at this
  have hunitJ : ∀ t : Q.primeCompl, IsUnit ((ιR.comp j.toRingHom) (t : B)) := fun t =>
    IsLocalization.map_units S (⟨j t, fun h => t.2 ((hjI t).1 h)⟩ : I.primeCompl)
  let Jq : (Localization.AtPrime Q) →+* S := IsLocalization.lift (M := Q.primeCompl) hunitJ
  have hJq : ∀ b, Jq (algebraMap B (Localization.AtPrime Q) b) = ιR (j b) := fun b => IsLocalization.lift_eq hunitJ b
  have hMprime : (maximalIdeal S).IsPrime := (maximalIdeal.isMaximal S).isPrime
  have hJqmax : ∀ z ∈ maximalIdeal (Localization.AtPrime Q), Jq z ∈ maximalIdeal S := by
    intro z hz
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
    have hb : b ∈ Q := (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime Q) Q b t).1 hz
    have e : Jq (IsLocalization.mk' (Localization.AtPrime Q) b t) * ιR (j t) = ιR (j b) := by
      rw [← hJq, ← hJq, ← map_mul, IsLocalization.mk'_spec]
    have hjb : ιR (j b) ∈ maximalIdeal S := (hmemM _).2 ((hjI b).2 hb)
    rw [← e] at hjb
    exact (hMprime.mem_or_mem hjb).resolve_right (fun h => t.2 ((hjI t).1 ((hmemM _).1 h)))
  have hJqsq : ∀ z ∈ maximalIdeal (Localization.AtPrime Q) ^ 2, Jq z ∈ maximalIdeal S ^ 2 := by
    intro z hz
    rw [pow_two] at hz ⊢
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul]; exact Ideal.mul_mem_mul (hJqmax a ha) (hJqmax b hb)
    · rw [map_add]; exact add_mem hx hy

  let Δ : Fin ρ → Derivation k S S := fun m => localizeDerivation I (δt m)
  have hΔ : ∀ m z, Δ m (ιR z) = ιR (δt m z) := fun m z => localizeDerivation_algebraMap I (δt m) z
  let lδ : Fin ρ → Derivation k (Localization.AtPrime Q) (Localization.AtPrime Q) := fun m => localizeDerivation Q (δ m : Derivation k B B)
  have hcompO : ∀ m z, Δ m (Jq z) = Jq (lδ m z) := by
    intro m
    refine leibnizMaps_eq_of_localization_units Q.primeCompl Jq (fun t ht => ?_) (fun z => Δ m (Jq z)) (fun z => Jq (lδ m z))
      (fun a b => ?_) (fun a b => ?_) (fun b => ?_)
    · rw [hJq]; exact hunitJ ⟨t, ht⟩
    · rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    · rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    · rw [hJq, hΔ, hcomp, ← hJq, localizeDerivation_algebraMap]

  have hXspan : ∀ jj, ∃ zc : Fin ρ → (Localization.AtPrime Q), ∑ m, zc m • lδ m = Xb jj := by
    intro jj
    have h := (hX.1 jj).1
    rw [localizeDerivationModule_eq_span_localizeDerivation Q δ] at h
    exact (Submodule.mem_span_range_iff_exists_fun (Localization.AtPrime Q)).1 h
  choose zc hzc using hXspan
  have hXz : ∀ jj z, Xb jj z = ∑ m, zc jj m * lδ m z := by
    intro jj z
    rw [← hzc jj, sum_smul_derivation_apply]

  have hunitL : ∀ g : nonZeroDivisors (PowerSeries k), IsUnit ((ιR.comp (embedTVariable k n).toRingHom) (g : PowerSeries k)) := by
    intro g
    refine IsLocalization.map_units S (⟨embedTVariable k n g, fun h => ?_⟩ : I.primeCompl)
    exact nonZeroDivisors.coe_ne_zero g (eq_zero_of_embedTVariable_mem_curveIdeal h)
  let lam : LaurentSeries k →+* S := IsLocalization.lift (M := nonZeroDivisors (PowerSeries k)) hunitL
  have hlam : ∀ g : PowerSeries k, lam (HahnSeries.ofPowerSeries ℤ k g) = ιR (embedTVariable k n g) := fun g =>
    IsLocalization.lift_eq hunitL g
  let χS : ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) →+* S := lam.comp χ
  let cv' : Fin s → ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) := fun jj => ⟨cv jj, IntermediateField.subset_adjoin (ResidueField (Localization.AtPrime Q)) _ ⟨jj, rfl⟩⟩

  let T : (Fin s → (Localization.AtPrime Q)) → S := fun w => ∑ jj, χS (cv' jj) * Jq (w jj)
  have T_sub : ∀ w w' : Fin s → (Localization.AtPrime Q), T (fun jj => w jj - w' jj) = T w - T w' := by
    intro w w'; simp only [T, map_sub, mul_sub, Finset.sum_sub_distrib]
  have T_mul : ∀ (w : Fin s → (Localization.AtPrime Q)) (g : (Localization.AtPrime Q)), T (fun jj => w jj * g) = T w * Jq g := by
    intro w g; simp only [T, map_mul, Finset.sum_mul, _root_.mul_assoc]
  have T_sum : ∀ {ι : Type} [Fintype ι] (w : ι → Fin s → (Localization.AtPrime Q)), T (fun jj => ∑ l, w l jj) = ∑ l, T (w l) := by
    intro ι _ w; simp only [T, map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  have T_sq : ∀ w : Fin s → (Localization.AtPrime Q), (∀ jj, w jj ∈ maximalIdeal (Localization.AtPrime Q) ^ 2) → T w ∈ maximalIdeal S ^ 2 := fun w hw =>
    Ideal.sum_mem _ fun jj _ => Ideal.mul_mem_left _ _ (hJqsq _ (hw jj))
  have T_max : ∀ w : Fin s → (Localization.AtPrime Q), (∀ jj, w jj ∈ maximalIdeal (Localization.AtPrime Q)) → T w ∈ maximalIdeal S := fun w hw =>
    Ideal.sum_mem _ fun jj _ => Ideal.mul_mem_left _ _ (hJqmax _ (hw jj))

  let h : Fin ρ → S := fun m => T (fun jj => zc jj m)
  let ξ : Derivation k S S := ∑ m, h m • Δ m
  have hξJ : ∀ z, ξ (Jq z) = T (fun jj => Xb jj z) := by
    intro z
    simp only [ξ, CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, hcompO, hXz, h]
    rw [T_sum]
    exact Finset.sum_congr rfl fun m _ => (T_mul _ _).symm
  have hξR : ∀ z, ξ (ιR z) = ∑ m, h m * ιR (δt m z) := by
    intro z; simp only [ξ, CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, hΔ]
  have hξt : ∀ g, ξ (ιR (embedTVariable k n g)) = 0 := by
    intro g; rw [hξR]; simp [derivation_embedTVariable_eq_zero' (δt _) (ht _) g]
  have hξx : ∀ i, ξ (ιR (MvPowerSeries.X (some i))) = T (fun jj => Xb jj (algebraMap B (Localization.AtPrime Q) (y i))) := by
    intro i
    have e : MvPowerSeries.X (some i) = j (y i) - embedTVariable k n (ψ (y i)) := by rw [hy]; ring
    rw [e, map_sub, map_sub, hξt, sub_zero, ← hJq, hξJ]

  let ϑ : ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) →+* ResidueField S := (residue S).comp χS
  let θ : (Localization.AtPrime Q) →+* ResidueField S := (residue S).comp Jq
  have hcompat : ∀ z : (Localization.AtPrime Q), ϑ (algebraMap (ResidueField (Localization.AtPrime Q)) ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) (residue (Localization.AtPrime Q) z)) = θ z := by
    intro z
    have hext := IsLocalization.ringHom_ext Q.primeCompl (j := (ϑ.comp (algebraMap (ResidueField (Localization.AtPrime Q)) ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)))).comp (residue (Localization.AtPrime Q))) (k := θ)
      (RingHom.ext fun b => by
        simp only [RingHom.comp_apply, ϑ, θ, χS]
        rw [hχ b, hlam, hJq]
        rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub, hmemM]
        have := I.neg_mem (hjψ b); rwa [neg_sub] at this)
    exact congrArg (fun F : (Localization.AtPrime Q) →+* ResidueField S => F z) hext
  have hT_res : ∀ w : Fin s → (Localization.AtPrime Q), residue S (T w) = ∑ jj, ϑ (cv' jj) * θ (w jj) := by
    intro w; simp only [T, map_sum, map_mul]; rfl

  let A : Matrix (Fin c) (Fin c) S := fun i l => T (fun jj => a jj i l)
  let G : Matrix (Fin r) (Fin c) S := fun l i => T (fun jj => γ jj l i)
  have hAnil : IsNilpotent (A.map (residue S)) := by
    let A' : Matrix (Fin c) (Fin c) ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) :=
      Matrix.of fun i l => ∑ jj, cv' jj * algebraMap (ResidueField (Localization.AtPrime Q)) ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) (residue (Localization.AtPrime Q) (a jj i l))
    have hval : A'.map (algebraMap ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) (AlgebraicClosure (ResidueField (Localization.AtPrime Q)))) = ∑ jj, cv jj • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField (Localization.AtPrime Q)) (AlgebraicClosure (ResidueField (Localization.AtPrime Q))) (residue (Localization.AtPrime Q) (a jj i l))) := by
      ext i l
      simp [A', Matrix.sum_apply, cv']
    obtain ⟨N, hN⟩ := hnil
    have hA'N : A' ^ N = 0 := by
      apply Matrix.map_injective (algebraMap ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)) (AlgebraicClosure (ResidueField (Localization.AtPrime Q)))).injective
      dsimp only
      rw [Matrix.map_pow, hval, hN, Matrix.map_zero _ (map_zero _)]
    have hAA : A.map (residue S) = A'.map ϑ := by
      ext i l
      rw [Matrix.map_apply, Matrix.map_apply]
      show residue S (T (fun jj => a jj i l)) = ϑ (A' i l)
      rw [hT_res]
      simp only [A', Matrix.of_apply, map_sum, map_mul, hcompat]
    refine ⟨N, ?_⟩
    rw [hAA, ← Matrix.map_pow, hA'N]; simp
  let C : Matrix (Fin c ⊕ Fin r) (Fin c ⊕ Fin r) S := Matrix.fromBlocks A 0 G 0
  have hC : IsNilpotent (C.map (residue S)) := by
    have : C.map (residue S) = Matrix.fromBlocks (A.map (residue S)) 0 (G.map (residue S)) 0 := by
      simp [C, Matrix.fromBlocks_map]
    rw [this]; exact isNilpotent_fromBlocks_zero_zero _ _ hAnil

  let e : Fin c ⊕ Fin r → S := Sum.elim (fun i => Jq (f i)) (fun l => Jq (u l))
  have he : ∀ b, e b ∈ maximalIdeal S := by
    rintro (i | l)
    · exact hJqmax _ (hf i)
    · exact hJqmax _ (hu l)
  have hspanM : maximalIdeal S = Ideal.span (Set.range fun l => ιR (MvPowerSeries.X (some l))) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    show Ideal.map ιR (Ideal.span _) = _
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hEx : ∀ b, ∃ cf : Fin n → S, ∑ l, cf l • ιR (MvPowerSeries.X (some l)) = e b := by
    intro b
    have := he b
    rw [hspanM] at this
    exact (Submodule.mem_span_range_iff_exists_fun S).1 this
  choose Em hEm using hEx
  have hE : ∀ b, e b - ∑ l, Em b l * ιR (MvPowerSeries.X (some l)) ∈ maximalIdeal S ^ 2 := by
    intro b; rw [← hEm b]; simp

  choose α β0 hαβ using fun jj i => hE1 _ ((hX.1 jj).2 (algebraMap B (Localization.AtPrime Q) (y i)))
  let β : Matrix (Fin n) (Fin c ⊕ Fin r) S := fun i =>
    Sum.elim (fun l => T (fun jj => α jj i l)) (fun l => T (fun jj => β0 jj i l))
  have h1 : ∀ i, ξ (ιR (MvPowerSeries.X (some i))) - ∑ b, β i b * e b ∈ maximalIdeal S ^ 2 := by
    intro i
    have e1 := T_sub (fun jj => Xb jj (algebraMap B (Localization.AtPrime Q) (y i)) - ∑ l, α jj i l * f l) (fun jj => ∑ l, β0 jj i l * u l)
    have e2 := T_sub (fun jj => Xb jj (algebraMap B (Localization.AtPrime Q) (y i))) (fun jj => ∑ l, α jj i l * f l)
    have e3 := T_sum (fun l jj => α jj i l * f l)
    have e4 := T_sum (fun l jj => β0 jj i l * u l)
    have e5 : ∀ l, T (fun jj => α jj i l * f l) = T (fun jj => α jj i l) * Jq (f l) := fun l => T_mul _ _
    have e6 : ∀ l, T (fun jj => β0 jj i l * u l) = T (fun jj => β0 jj i l) * Jq (u l) := fun l => T_mul _ _
    beta_reduce at e1 e2 e3 e4
    have key : ξ (ιR (MvPowerSeries.X (some i))) - ∑ b, β i b * e b =
        T (fun jj => Xb jj (algebraMap B (Localization.AtPrime Q) (y i)) - ∑ l, α jj i l * f l - ∑ l, β0 jj i l * u l) := by
      rw [e1, e2, e3, e4, hξx, Fintype.sum_sum_type]
      simp only [β, e, Sum.elim_inl, Sum.elim_inr, e5, e6]
      ring
    rw [key]; exact T_sq _ fun jj => hαβ jj i
  have h2 : ∀ b, ξ (e b) - ∑ b', C b b' * e b' ∈ maximalIdeal S ^ 2 := by
    rintro (i | l)
    · have e2 := T_sub (fun jj => Xb jj (f i)) (fun jj => ∑ l, a jj i l * f l)
      have e3 := T_sum (fun l jj => a jj i l * f l)
      have e5 : ∀ l, T (fun jj => a jj i l * f l) = T (fun jj => a jj i l) * Jq (f l) := fun l => T_mul _ _
      beta_reduce at e2 e3
      have key : ξ (e (Sum.inl i)) - ∑ b', C (Sum.inl i) b' * e b' =
          T (fun jj => Xb jj (f i) - ∑ l, a jj i l * f l) := by
        rw [e2, e3, Fintype.sum_sum_type]
        simp only [e, C, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, MulZeroClass.zero_mul, Finset.sum_const_zero, add_zero, hξJ, A, e5]
        simp [Matrix.fromBlocks, e5]
      rw [key]; exact T_sq _ fun jj => ha jj i
    · have e2 := T_sub (fun jj => Xb jj (u l)) (fun jj => ∑ i, γ jj l i * f i)
      have e3 := T_sum (fun i jj => γ jj l i * f i)
      have e5 : ∀ i, T (fun jj => γ jj l i * f i) = T (fun jj => γ jj l i) * Jq (f i) := fun i => T_mul _ _
      beta_reduce at e2 e3
      have key : ξ (e (Sum.inr l)) - ∑ b', C (Sum.inr l) b' * e b' =
          T (fun jj => Xb jj (u l) - ∑ i, γ jj l i * f i) := by
        rw [e2, e3, Fintype.sum_sum_type]
        simp only [e, C, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, MulZeroClass.zero_mul, Finset.sum_const_zero, add_zero, hξJ, G, e5]
        simp [Matrix.fromBlocks, G, e5]
      rw [key]; exact T_sq _ fun jj => hγ jj l

  have sq_of_map : ∀ z, ιR z ∈ maximalIdeal S ^ 2 → z ∈ I ^ 2 := by
    intro z hz
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at hz
    obtain ⟨⟨x1, x2⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff I.primeCompl S).1 hz
    rw [← map_mul] at hx
    obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists I.primeCompl S).1 hx
    refine mem_curveIdeal_sq_of_mul_mem_curveIdeal_sq (D := (cc : MvPowerSeries (Option (Fin n)) k) * (x2 : MvPowerSeries (Option (Fin n)) k)) ?_ ?_
    · intro hm
      rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h' | h'
      · exact cc.2 h'
      · exact x2.2 h'
    · have : (cc : MvPowerSeries (Option (Fin n)) k) * (x2 : MvPowerSeries (Option (Fin n)) k) * z =
          (cc : MvPowerSeries (Option (Fin n)) k) * (x1 : MvPowerSeries (Option (Fin n)) k) := by
        rw [← hcc]; ring
      rw [this]; exact Ideal.mul_mem_left _ _ x1.2
  have hxM : ∀ i, ιR (MvPowerSeries.X (some i)) ∈ maximalIdeal S := fun i =>
    (hmemM _).2 (Ideal.subset_span ⟨i, rfl⟩)
  have hnotM : ∀ d : I.primeCompl, ιR d ∉ maximalIdeal S := fun d h => d.2 ((hmemM _).1 h)
  have cancelM : ∀ (d : I.primeCompl) (w : S), ιR d * w ∈ maximalIdeal S → w ∈ maximalIdeal S := fun d w h =>
    (hMprime.mem_or_mem h).resolve_left (hnotM d)
  have hind : ∀ cS : Fin n → S, ∑ l, cS l * ιR (MvPowerSeries.X (some l)) ∈ maximalIdeal S ^ 2 →
      ∀ l, cS l ∈ maximalIdeal S := by
    intro cS hcS
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite I.primeCompl cS
    choose c' hc' using hd
    have hsum : ιR (∑ l, MvPowerSeries.X (some l) * c' l) = ιR d * ∑ l, cS l * ιR (MvPowerSeries.X (some l)) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hc' l, Algebra.smul_def]; ring
    have hI2 : ∑ l, MvPowerSeries.X (some l) * c' l ∈ I ^ 2 :=
      sq_of_map _ (by rw [hsum]; exact Ideal.mul_mem_left _ _ hcS)
    intro l
    have := (hmemM _).2 (mem_curveIdeal_of_sum_X_mul_mem_curveIdeal_sq c' hI2 l)
    rw [hc' l, Algebra.smul_def] at this
    exact cancelM d _ this

  obtain ⟨D1, hD1⟩ := IsLocalization.exist_integer_multiples_of_finite I.primeCompl h
  choose aR haR using hD1
  have haR' : ∀ m, ιR (aR m) = ιR D1 * h m := fun m => by rw [haR m, Algebra.smul_def]
  let DR : Derivation k (MvPowerSeries (Option (Fin n)) k) (MvPowerSeries (Option (Fin n)) k) := ∑ m, aR m • δt m
  have hDR : ∀ z, ιR (DR z) = ιR D1 * ξ (ιR z) := by
    intro z
    simp only [DR, CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, map_sum, map_mul, haR', hξR,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hξ : ∀ z, ξ z ∈ maximalIdeal S := by
    have hR : ∀ z, ξ (ιR z) ∈ maximalIdeal S := by
      intro z
      have hDRt : DR (MvPowerSeries.X none) = 0 := by
        simp [DR, CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, ht]
      have hDRx : ∀ i, DR (MvPowerSeries.X (some i)) ∈ I := by
        intro i
        rw [← hmemM, hDR, hξx]
        exact Ideal.mul_mem_left _ _ (T_max _ fun jj => (hX.1 jj).2 _)
      have := (hmemM _).2 (derivation_mem_curveIdeal_of_X_mem DR hDRt hDRx z)
      rw [hDR] at this
      exact cancelM D1 _ this
    intro z
    obtain ⟨⟨zz, d⟩, rfl⟩ := IsLocalization.mk'_surjective I.primeCompl z
    have e := IsLocalization.mk'_spec S zz d
    have e2 := congrArg ξ e
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e2
    have : ιR d * ξ (IsLocalization.mk' S zz d) = ξ (ιR zz) - IsLocalization.mk' S zz d * ξ (ιR d) := by
      rw [← e2]; ring
    exact cancelM d _ (by rw [this]; exact sub_mem (hR zz) (Ideal.mul_mem_left _ _ (hR d)))

  let Emm : Matrix (Fin c ⊕ Fin r) (Fin n) S := Em
  obtain ⟨hL1, hLnil⟩ := linearPart_isNilpotent_of_block ξ hξ (fun i => ιR (MvPowerSeries.X (some i))) hxM hind e Emm hE β h1 C h2 hC
  set LmS : Matrix (Fin n) (Fin n) S := β * Emm with hLmS
  obtain ⟨D2, hD2⟩ := IsLocalization.exist_integer_multiples_of_finite I.primeCompl
    (fun p : Fin n × Fin n => LmS p.1 p.2)
  choose LR hLR using hD2
  have hLR' : ∀ i l, ιR (LR (i, l)) = ιR D2 * LmS i l := fun i l => by rw [hLR (i, l), Algebra.smul_def]

  refine ⟨fun m => (D2 : MvPowerSeries (Option (Fin n)) k) * aR m,
    Matrix.of fun i l => (D1 : MvPowerSeries (Option (Fin n)) k) * LR (i, l), ?_, ?_, ?_⟩
  ·
    by_contra hall
    push_neg at hall
    have hhM : ∀ m, h m ∈ maximalIdeal S := by
      intro m
      have := (hmemM _).2 (hall m)
      rw [map_mul, haR', ← _root_.mul_assoc] at this
      exact cancelM D1 _ (by
        have h' := cancelM D2 _ (by rw [_root_.mul_assoc] at this; exact this)
        exact h')
    letI : Algebra (ResidueField (Localization.AtPrime Q)) (ResidueField S) :=
      (ϑ.comp (algebraMap (ResidueField (Localization.AtPrime Q))
        ↥(IntermediateField.adjoin (ResidueField (Localization.AtPrime Q)) (Set.range cv)))).toAlgebra
    haveI : FaithfulSMul (ResidueField (Localization.AtPrime Q)) (ResidueField S) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have hli : LinearIndependent (ResidueField (Localization.AtPrime Q))
        (fun jj (m : Fin ρ) => residue (Localization.AtPrime Q) (zc jj m)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg jj
      choose b hb using fun jj => residue_surjective (R := Localization.AtPrime Q) (g jj)
      have hbm : ∀ m, ∑ jj, b jj * zc jj m ∈ maximalIdeal (Localization.AtPrime Q) := by
        intro m
        rw [← residue_eq_zero_iff, map_sum]
        have := congrFun hg m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        simpa [map_mul, hb] using this
      have hmem : ∑ jj, b jj • Xb jj ∈ maximalIdeal (Localization.AtPrime Q) • localizeDerivationModule TT Q := by
        have : ∑ jj, b jj • Xb jj = ∑ m, (∑ jj, b jj * zc jj m) • lδ m := by
          simp only [← hzc, Finset.smul_sum, smul_smul, Finset.sum_smul]; rw [Finset.sum_comm]
        rw [this]
        refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem_smul (hbm m) ?_
        rw [localizeDerivationModule_eq_span_localizeDerivation Q δ]; exact Submodule.subset_span ⟨m, rfl⟩
      have := hX.2.2 b hmem jj
      rw [← hb jj]; exact (residue_eq_zero_iff _).2 this
    have hli' := (linearIndependent_algebraMap_comp_iff (R := ResidueField (Localization.AtPrime Q))
      (S := ResidueField S)).2 hli
    have hz := Fintype.linearIndependent_iff.1 hli' (fun jj => ϑ (cv' jj)) (by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
      have h0 := (residue_eq_zero_iff _).2 (hhM m)
      simp only [h] at h0
      rw [hT_res] at h0
      rw [← h0]
      exact Finset.sum_congr rfl fun jj _ => by rw [← hcompat]; rfl)
    apply hcv
    funext jj
    have h0 : cv' jj = 0 := ϑ.injective (by rw [hz jj, map_zero])
    have := congrArg Subtype.val h0
    simpa [cv'] using this
  · intro i
    apply sq_of_map
    have hL := hL1 i
    beta_reduce at hL
    have e : ιR ((∑ m, ((D2 : MvPowerSeries (Option (Fin n)) k) * aR m) • δt m) (MvPowerSeries.X (some i)) -
        ∑ l, (Matrix.of fun i l => (D1 : MvPowerSeries (Option (Fin n)) k) * LR (i, l)) i l *
          MvPowerSeries.X (some l)) =
        ιR D2 * ιR D1 * (ξ (ιR (MvPowerSeries.X (some i))) -
          ∑ l, LmS i l * ιR (MvPowerSeries.X (some l))) := by
      simp only [CodimOne.PowerSeries.derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
        haR', hLR', hξR, Matrix.of_apply, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; exact Ideal.mul_mem_left _ _ hL
  · intro i l
    rw [← hmemM]
    have hpow : (Matrix.of fun i l => (D1 : MvPowerSeries (Option (Fin n)) k) * LR (i, l)).map ιR =
        (ιR D1 * ιR D2) • LmS := by
      ext i l; simp [hLR']; ring
    have e : ιR (((Matrix.of fun i l => (D1 : MvPowerSeries (Option (Fin n)) k) * LR (i, l)) ^ n) i l) =
        (ιR D1 * ιR D2) ^ n * (LmS ^ n) i l := by
      rw [show ιR (((Matrix.of fun i l => (D1 : MvPowerSeries (Option (Fin n)) k) * LR (i, l)) ^ n) i l) =
        (((Matrix.of fun i l => (D1 : MvPowerSeries (Option (Fin n)) k) * LR (i, l)) ^ n).map ιR) i l from rfl,
        Matrix.map_pow, hpow, smul_pow, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    refine Ideal.mul_mem_left _ _ ?_
    have h0 := matrix_pow_dim_eq_zero_of_isNilpotent_field _ hLnil
    have h1' : residue S ((LmS ^ n) i l) = 0 := by
      have := congrFun (congrFun h0 i) l
      rwa [← Matrix.map_pow, Matrix.map_apply] at this
    exact (residue_eq_zero_iff _).1 h1'

end Foliation.AllRanks.Local.GoodLocus
