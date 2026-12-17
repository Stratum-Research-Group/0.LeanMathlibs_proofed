import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodIndependentOfBasis
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodBasisChange

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing Statement.RationalCharts GoodLocus MvPolynomial

theorem exists_nonvanishing_of_only_trivial_zero {B κ L : Type u} [CommRing B] [Field κ] [Field L] [Algebra κ L] [IsAlgClosed L] (π : B →+* κ)
    (hπ : ∀ y : κ, ∃ a b : B, π b ≠ 0 ∧ y = π a / π b) {s : ℕ} {ι : Type} [Fintype ι] (G : ι → MvPolynomial (Fin s) B)
    (h : ∀ cv : Fin s → L, (∀ i, eval₂ ((algebraMap κ L).comp π) cv (G i) = 0) → cv = 0) :
    ∃ d : B, π d ≠ 0 ∧ ∀ (L' : Type u) [Field L'] (φ : B →+* L'), (∀ b, π b = 0 → φ b = 0) → φ d ≠ 0 →
      ∀ cv : Fin s → L', (∀ i, eval₂ φ cv (G i) = 0) → cv = 0 := by
  classical
  have hden : ∀ p : MvPolynomial (Fin s) κ, ∃ d : B, π d ≠ 0 ∧ ∃ H, map π H = C (π d) * p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C y =>
      obtain ⟨a, b, hb, rfl⟩ := hπ y
      exact ⟨b, hb, C a, by rw [map_C, ← C_mul, mul_div_cancel₀ _ hb]⟩
    | add p q hp hq =>
      obtain ⟨d, hd, H, e⟩ := hp
      obtain ⟨d', hd', H', e'⟩ := hq
      exact ⟨d * d', by rw [map_mul]; exact mul_ne_zero hd hd', C d' * H + C d * H', by
        simp only [map_add, map_mul, map_C, e, e']; ring⟩
    | mul_X p j hp =>
      obtain ⟨d, hd, H, e⟩ := hp
      exact ⟨d, hd, H * X j, by rw [map_mul, map_X, e, mul_assoc]⟩
  have key : ∀ j : Fin s, ∃ d : B, π d ≠ 0 ∧ ∃ (N : ℕ) (H : ι → MvPolynomial (Fin s) B),
      map π (C d * X j ^ N - ∑ i, H i * G i) = 0 := by
    intro j
    have hj : (X j : MvPolynomial (Fin s) κ) ∈ (Ideal.span (Set.range fun i => map π (G i))).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
      intro cv hcv
      have := h cv fun i => by
        have := hcv _ (Ideal.subset_span ⟨i, rfl⟩)
        rwa [aeval_def, eval₂_map] at this
      simp [this]
    obtain ⟨N, hN⟩ := hj
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 hN
    choose d hd H hH using fun i => hden (g i)
    refine ⟨∏ i, d i, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hd i, N,
      fun i => C (∏ i' ∈ Finset.univ.erase i, d i') * H i, ?_⟩
    rw [map_sub, map_mul, map_pow, map_X, map_C, ← hg, Finset.mul_sum, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_C, hH, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, C_mul]
    ring
  choose d hd N H hH using key
  refine ⟨∏ j, d j, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hd j, fun L' _ φ hφ h0 cv hcv => ?_⟩
  funext j
  have hz : eval₂ φ cv (C (d j) * X j ^ N j - ∑ i, H j i * G i) = 0 := by
    rw [eval₂_eq]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hφ _ (by rw [← coeff_map, hH, MvPolynomial.coeff_zero_apply]), zero_mul]
  rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_sum] at hz
  simp only [eval₂_mul, hcv, mul_zero, Finset.sum_const_zero, sub_zero] at hz
  rw [map_prod] at h0
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hz).resolve_left (Finset.prod_ne_zero_iff.1 h0 j (Finset.mem_univ j)))

variable {k : Type u} [Field k] {O : Type u} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem isStronglyGood_of_independent_mod_sq [IsNoetherianRing O] {TT : Submodule O (Derivation k O O)}
    (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) {s c : ℕ} {X : Fin s → Derivation k O O} (hX : IsSingularDerivationBasis TT X)
    {g : Fin c → O} (hg : ∀ i, IsInvariantCotangentElt TT (g i))
    (hind : ∀ b : Fin c → O, ∑ i, b i * g i ∈ maximalIdeal O ^ 2 → ∀ i, b i ∈ maximalIdeal O)
    {a : Fin s → Fin c → Fin c → O} (ha : ∀ j i, X j (g i) - ∑ l, a j i l * g l ∈ maximalIdeal O ^ 2) (hN : NoNilpotentIsotropyMatrix a) :
    IsStronglyGood TT := by
  classical
  obtain ⟨c', f, hf⟩ := exists_isInvariantCotangentBasis TT
  choose a' ha' using fun j i => hf.2.1 _ (isInvariantCotangentElt_apply_of_isSingularDerivationIn_involutive hinv (hX.1 j) (hf.1 i))
  choose P hP using fun i => hf.2.1 _ (hg i)
  refine ⟨s, c', X, f, a', hX, hf, ha', fun cv hcv hnil => hN cv hcv ?_⟩
  let ψ : O →+* AlgebraicClosure (ResidueField O) := (algebraMap (ResidueField O) _).comp (residue O)
  let Pm : Matrix (Fin c) (Fin c') O := Matrix.of P
  have hint : ∀ j, (Matrix.of (a j) * Pm).map ψ = (Pm * Matrix.of (a' j)).map ψ := by
    intro j
    ext i l
    have h1 := isActionMatrix_subst (f := g) (f0 := f) (Y := X j) (M := Matrix.of (a j)) (ha j) (P := Pm) hP i
    have h2 := isActionMatrix_apply_subst (f := g) (hX.1 j).2 (fun l => (hf.1 l).1) (M0 := Matrix.of (a' j)) (ha' j)
      (P := Pm) hP i
    have h3 := residue_coeff_eq_of_isInvariantCotangentBasis hf (b := (Matrix.of (a j) * Pm) i) (b' := (Pm * Matrix.of (a' j)) i)
      (by have := sub_mem h2 h1; rwa [sub_sub_sub_cancel_left] at this) l
    exact congrArg (algebraMap (ResidueField O) _) h3
  have hli : LinearIndependent (ResidueField O) (Pm.map (residue O)).row := by
    rw [Fintype.linearIndependent_iff]
    intro b hb i
    choose b' hb' using fun i => residue_surjective (b i)
    rw [← hb', residue_eq_zero_iff]
    refine hind b' ?_ i
    have e : ∑ i, b' i * g i = ∑ i, b' i * (g i - ∑ l, P i l * f l) + ∑ l, (∑ i, b' i * P i l) * f l := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun l i => b' i * (P i l * f l))]; ring
    rw [e]
    refine add_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hP i)) (Ideal.sum_mem _ fun l _ => ?_)
    rw [pow_two]
    refine Ideal.mul_mem_mul ((residue_eq_zero_iff _).1 ?_) (hf.1 l).1
    simpa [hb', Pm, Matrix.row] using congrFun hb l
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin c') (Fin c) (ResidueField O), Pm.map (residue O) * R = 1 := by
    obtain ⟨r, hr⟩ := (Pm.map (residue O)).vecMulLinear.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 hli))
    refine ⟨Matrix.of fun l => r (Pi.single l 1), Matrix.ext fun i i' => ?_⟩
    have := congrFun (LinearMap.congr_fun hr (Pi.single i 1)) i'
    rw [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul, pi_eq_sum_univ' (Matrix.row _ i),
      map_sum] at this
    simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm, Matrix.row] using this
  have hR' : Pm.map ψ * R.map (algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))) = 1 := by
    have := congrArg (fun M => M.map (algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)))) hR
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  obtain ⟨N, hN'⟩ := hnil
  set M := ∑ j, cv j • Matrix.of (fun i l : Fin c => ψ (a j i l)) with hM
  set M' := ∑ j, cv j • Matrix.of (fun i l : Fin c' => ψ (a' j i l)) with hM'
  have hMP : M * Pm.map ψ = Pm.map ψ * M' := by
    rw [hM, hM', Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    have := hint j
    rw [Matrix.map_mul, Matrix.map_mul] at this
    exact congrArg _ this
  have hpow : ∀ n : ℕ, M ^ n * Pm.map ψ = Pm.map ψ * M' ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  refine ⟨N, ?_⟩
  show M ^ N = 0
  rw [← Matrix.mul_one (M ^ N), ← hR', ← Matrix.mul_assoc, hpow, show M' ^ N = 0 from hN', Matrix.mul_zero,
    Matrix.zero_mul]

theorem exists_adapted_basis [IsNoetherianRing O] [IsDomain O] {TT : Submodule O (Derivation k O O)} [Module.Free O TT]
    [Module.Finite O TT] (S : Set O)
    (hS : ∀ Z : Derivation k O O, (∀ g ∈ S, Z g ∈ maximalIdeal O) → ∀ g, Z g ∈ maximalIdeal O)
    {s c : ℕ} {X : Fin s → Derivation k O O} {f : Fin c → O} {a : Fin s → Fin c → Fin c → O} (h : IsIsotropyConormalData TT X f a) :
    ∃ (t : ℕ) (Y : Fin t → Derivation k O O) (b : Fin t → O) (X' : Fin s → Derivation k O O),
      (∀ i, Y i ∈ TT) ∧ (∀ l, b l ∈ S) ∧ (∀ i l, Y i (b l) = if i = l then 1 else 0) ∧ (∀ j, IsSingularDerivationIn TT (X' j)) ∧
      (∀ j l, X' j (b l) = 0) ∧ (∀ j i, X' j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2) ∧
      (∀ Z ∈ TT, ∃ e : Fin t ⊕ Fin s → O, Z = ∑ v, e v • Sum.elim Y X' v) ∧
      LinearIndependent O (Sum.elim Y X') := by
  classical
  let Gd : ℕ → Prop := fun t => ∃ (Y : Fin t → Derivation k O O) (b : Fin t → O), (∀ i, Y i ∈ TT) ∧ (∀ l, b l ∈ S) ∧
    ∀ i l, Y i (b l) = if i = l then 1 else 0
  have hev : ∀ {t : ℕ} {Y : Fin t → Derivation k O O} {b : Fin t → O}, (∀ i l, Y i (b l) = if i = l then 1 else 0) →
      ∀ (e : Fin t → O) l, (∑ i, e i • Y i) (b l) = e l := fun hY e l => by
    simp [derivation_finset_sum_apply, hY]
  have hbd : ∀ t, Gd t → t ≤ Module.finrank O TT := by
    rintro t ⟨Y, b, hY, -, hYb⟩
    have : LinearIndependent O fun i => (⟨Y i, hY i⟩ : TT) := Fintype.linearIndependent_iff.2 fun e he l => by
      rw [← hev hYb e l, show ∑ i, e i • Y i = 0 by simpa using congrArg Subtype.val he]; rfl
    simpa using this.fintype_card_le_finrank
  obtain ⟨Y, b, hY, hb, hYb⟩ : Gd (Nat.findGreatest Gd (Module.finrank O TT)) :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hmax : ¬ Gd (Nat.findGreatest Gd (Module.finrank O TT) + 1) := fun hg =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbd _ hg) hg
  generalize Nat.findGreatest Gd (Module.finrank O TT) = t at Y b hY hb hYb hmax
  have hii : ∀ Z ∈ TT, (∀ l, Z (b l) = 0) → IsSingularDerivationIn TT Z := by
    refine fun Z hZ h0 => ⟨hZ, hS Z fun g hg => ?_⟩
    by_contra hu
    obtain ⟨w, hw⟩ := (notMem_maximalIdeal.1 hu).exists_left_inv
    refine hmax ⟨Fin.cons (w • Z) fun i => Y i - (Y i g * w) • Z, Fin.cons g b, fun i => ?_, fun l => ?_, fun i l => ?_⟩
    · exact Fin.cases (TT.smul_mem _ hZ) (fun i => sub_mem (hY i) (TT.smul_mem _ hZ)) i
    · exact Fin.cases hg hb l
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hw
      · simp [h0, (Fin.succ_ne_zero l).symm]
      · simp [mul_assoc, hw]
      · simp [h0, hYb]
  let pr : Derivation k O O →ₗ[O] Derivation k O O :=
    { toFun := fun Z => Z - ∑ i, Z (b i) • Y i
      map_add' := fun Z W => by simp only [Derivation.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r Z => by
        simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, Finset.smul_sum, smul_smul] }
  have hpr : ∀ Z, pr Z = Z - ∑ i, Z (b i) • Y i := fun _ => rfl
  have hprT : ∀ Z ∈ TT, pr Z ∈ TT := fun Z hZ => sub_mem hZ (TT.sum_mem fun i _ => TT.smul_mem _ (hY i))
  have hprb : ∀ Z l, pr Z (b l) = 0 := fun Z l => by rw [hpr, Derivation.sub_apply, hev hYb, sub_self]
  have hdiff : ∀ j, X j - pr (X j) ∈ maximalIdeal O • TT := fun j => by
    rw [hpr, sub_sub_cancel]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ((h.1.1 j).2 _) (hY i)
  have hfg : (TT.map pr).FG := (Module.Finite.iff_fg.1 inferInstance).map pr
  have hG0 : TT.map pr ≤ Submodule.span O (Set.range fun j => pr (X j)) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (maximalIdeal_le_jacobson ⊥) ?_
    rintro _ ⟨Z, hZ, rfl⟩
    obtain ⟨e, he⟩ := h.1.2.1 _ (hii _ (hprT Z hZ) (hprb Z))
    have h1 : pr (pr Z - ∑ j, e j • X j) ∈ maximalIdeal O • TT.map pr := by
      rw [← Submodule.map_smul'']; exact Submodule.mem_map_of_mem he
    have h2 : pr (pr Z) = pr Z := by rw [hpr (pr Z)]; simp [hprb]
    rw [map_sub, h2, map_sum] at h1
    refine Submodule.mem_sup.2 ⟨∑ j, pr (e j • X j), Submodule.sum_mem _ fun j _ => ?_, _, h1, by abel⟩
    rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨t, Y, b, fun j => pr (X j), hY, hb, hYb, fun j => hii _ (hprT _ (h.1.1 j).1) (hprb _), fun j => hprb _,
    fun j i => ?_, fun Z hZ => ?_, ?_⟩
  · have := sub_mem (h.2.2 j i) (mem_maximalIdeal_smul_apply_isInvariantCotangentElt_mem_sq (hdiff j) (h.2.1.1 i))
    rwa [Derivation.sub_apply, sub_sub_sub_cancel_left] at this
  · obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 (hG0 ⟨Z, hZ, rfl⟩)
    exact ⟨Sum.elim (fun i => Z (b i)) e, by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]; rw [he, hpr]; abel⟩
  · have hm : ∀ v, Sum.elim Y (fun j => pr (X j)) v ∈ TT := by
      rintro (i | j)
      exacts [hY i, hprT _ (h.1.1 j).1]
    refine (Module.IsLocalRing.linearIndependent_of_flat (fun v => (⟨_, hm v⟩ : TT)) ?_).map' TT.subtype TT.ker_subtype
    rw [Fintype.linearIndependent_iff]
    intro e he
    choose e' he' using fun v => residue_surjective (e v)
    have h1 : (∑ v, e' v • (⟨_, hm v⟩ : TT)) ∈ maximalIdeal O • (⊤ : Submodule O TT) := by
      rw [← Submodule.Quotient.mk_eq_zero, ← TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
        LinearEquiv.map_eq_zero_iff, TensorProduct.tmul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) he
      rw [TensorProduct.tmul_smul, ← he']; rfl
    have h2 : ∑ v, e' v • Sum.elim Y (fun j => pr (X j)) v ∈ maximalIdeal O • TT := by
      have := Submodule.mem_map_of_mem (f := TT.subtype) h1
      rwa [Submodule.map_smul'', Submodule.map_subtype_top, map_sum] at this
    rw [Fintype.sum_sum_type] at h2
    simp only [Sum.elim_inl, Sum.elim_inr] at h2
    have happ : ∀ Z ∈ maximalIdeal O • TT, ∀ g, Z g ∈ maximalIdeal O := fun Z hZ g =>
      Submodule.smul_induction_on hZ (fun r hr W _ => Ideal.mul_mem_right _ _ hr) fun W W' h h' => add_mem h h'
    have hl : ∀ l, e' (.inl l) ∈ maximalIdeal O := fun l => by
      have := happ _ h2 (b l)
      rw [Derivation.add_apply, hev hYb, derivation_finset_sum_apply] at this
      simpa [hprb] using this
    have h3 : ∑ j, e' (.inr j) • X j ∈ maximalIdeal O • TT := by
      have := add_mem (sub_mem h2 (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem_smul (hl i) (hY i)))
        (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => Submodule.smul_mem _ (e' (.inr j)) (hdiff j))
      simpa [smul_sub] using this
    rintro (i | j)
    · rw [← he', residue_eq_zero_iff]; exact hl i
    · rw [← he', residue_eq_zero_iff]; exact h.1.2.2 _ h3 j

end Foliation.AllRanks.Local.Uniformization
