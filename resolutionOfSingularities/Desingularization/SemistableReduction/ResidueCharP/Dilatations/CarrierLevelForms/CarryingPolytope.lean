import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LatticeShear
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g}

section
variable {D : MonomialData X.L}

theorem baseMonomial_add (hD : D.IsAdmissible X.ξ) (q q' : ℤ × (Fin D.r → ℤ)) : D.monomial (q + q') = D.monomial q * D.monomial q' :=
  laurentMonomial_add_of_ne_zero (LocalBlowupConditions.uniformizerForm_ne_zero X) hD.g0_ne q q'

theorem baseMonomial_nsmul (hD : D.IsAdmissible X.ξ) (n : ℕ) (q : ℤ × (Fin D.r → ℤ)) : D.monomial (n • q) = D.monomial q ^ n :=
  laurentMonomial_nsmul (LocalBlowupConditions.uniformizerForm_ne_zero X) hD.g0_ne n q

theorem baseMonomial_uniformizer (D : MonomialData X.L) : D.monomial ((1 : ℤ), (0 : Fin D.r → ℤ)) = X.L.uniformizerForm := laurentMonomial_uniformizer _ _

theorem baseMonomial_mem_of_mem_closure (hD : D.IsAdmissible X.ξ) {q : ℤ × (Fin D.r → ℤ)} (hq : q ∈ AddSubmonoid.closure (Set.range D.q)) : D.monomial q ∈ X.ξ := by
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hD.mem k
  | zero => rw [MonomialData.monomial, laurentMonomial_zero_exponent]; exact one_mem _
  | add x y _ _ hx hy => rw [baseMonomial_add hD]; exact mul_mem hx hy

theorem eq_zero_or_degree_pos_of_mem_closure (hD : D.IsAdmissible X.ξ) {q : ℤ × (Fin D.r → ℤ)} (hq : q ∈ AddSubmonoid.closure (Set.range D.q)) : q = 0 ∨ 0 < D.ℓ0 q := by
  induction hq using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact Or.inr (hD.pos k)
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx
    · rw [zero_add]; exact hy
    · rcases hy with rfl | hy
      · rw [add_zero]; exact Or.inr hx
      · right; rw [map_add]; exact add_pos hx hy

theorem one_le_levelForm_one_zero (hD : D.IsAdmissible X.ξ) (hπ : X.L.uniformizerForm ∈ X.ξ) : 1 ≤ D.ℓ0 ((1 : ℤ), (0 : Fin D.r → ℤ)) := by
  have h1 : ((1 : ℤ), (0 : Fin D.r → ℤ)) ∈ AddSubmonoid.closure (Set.range D.q) := hD.gen _ (by rw [baseMonomial_uniformizer]; exact hπ)
  rcases eq_zero_or_degree_pos_of_mem_closure hD h1 with h | h
  · exact absurd (congrArg Prod.fst h) one_ne_zero
  · exact h

theorem exists_baseMonomial_mul_pow_mem (hD : D.IsAdmissible X.ξ) (hπ : X.L.uniformizerForm ∈ X.ξ) (q : ℤ × (Fin D.r → ℤ)) : ∃ n : ℕ, D.monomial q * X.L.uniformizerForm ^ n ∈ X.ξ := by
  classical
  have hπ0 := LocalBlowupConditions.uniformizerForm_ne_zero X
  let Hs : AddSubgroup (ℤ × (Fin D.r → ℤ)) :=
    { carrier := {q | (∃ n : ℕ, D.monomial q * X.L.uniformizerForm ^ n ∈ X.ξ) ∧ ∃ n : ℕ, D.monomial (-q) * X.L.uniformizerForm ^ n ∈ X.ξ}
      zero_mem' := by
        have h0 : D.monomial 0 * X.L.uniformizerForm ^ 0 ∈ X.ξ := by rw [MonomialData.monomial, laurentMonomial_zero_exponent, pow_zero, one_mul]; exact one_mem _
        exact ⟨⟨0, h0⟩, ⟨0, by rw [neg_zero]; exact h0⟩⟩
      add_mem' := by
        rintro a b ⟨⟨n, hn⟩, ⟨n', hn'⟩⟩ ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩
        refine ⟨⟨n + m, ?_⟩, ⟨n' + m', ?_⟩⟩
        · have : D.monomial (a + b) * X.L.uniformizerForm ^ (n + m) = (D.monomial a * X.L.uniformizerForm ^ n) * (D.monomial b * X.L.uniformizerForm ^ m) := by
            rw [baseMonomial_add hD, pow_add]; ring
          rw [this]; exact mul_mem hn hm
        · have : D.monomial (-(a + b)) * X.L.uniformizerForm ^ (n' + m') = (D.monomial (-a) * X.L.uniformizerForm ^ n') * (D.monomial (-b) * X.L.uniformizerForm ^ m') := by
            rw [neg_add, baseMonomial_add hD, pow_add]; ring
          rw [this]; exact mul_mem hn' hm'
      neg_mem' := by
        rintro a ⟨h1, h2⟩
        exact ⟨h2, by rw [neg_neg]; exact h1⟩ }
  have h1 : ((1 : ℤ), (0 : Fin D.r → ℤ)) ∈ Hs := by
    refine ⟨⟨0, by rw [baseMonomial_uniformizer, pow_zero, mul_one]; exact hπ⟩, ⟨1, ?_⟩⟩
    rw [MonomialData.monomial, laurentMonomial_neg, laurentMonomial_uniformizer, pow_one, inv_mul_cancel₀ hπ0]
    exact one_mem _
  have hq : ∀ k, D.q k ∈ Hs := by
    intro k
    refine ⟨⟨0, by rw [pow_zero, mul_one]; exact hD.mem k⟩, ?_⟩
    obtain ⟨-, hx0, hrad⟩ := hD.mono _ (hD.mem k)
    have hp : X.L.uniformizerForm ∈ X.L.uniformizerIdeal X.ξ := Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hrad hp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨n, ?_⟩
    rw [MonomialData.monomial, laurentMonomial_neg, ← ha]
    have : (laurentMonomial X.L.uniformizerForm D.g0 (D.q k))⁻¹ * a • D.monomial (D.q k) = (a : X.L.FormField) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      show (D.monomial (D.q k))⁻¹ * ((a : X.L.FormField) * D.monomial (D.q k)) = a
      field_simp
    rw [this]; exact a.2
  have hs : ∀ i, ((0 : ℤ), (Pi.single i 1 : Fin D.r → ℤ)) ∈ Hs := by
    intro i
    rw [hD.rel i]
    refine add_mem ?_ (sum_mem fun k _ => zsmul_mem (hq k) _)
    have : ((D.n i, 0) : ℤ × (Fin D.r → ℤ)) = D.n i • ((1 : ℤ), (0 : Fin D.r → ℤ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [this]; exact zsmul_mem h1 _
  have hdec : q = q.1 • ((1 : ℤ), (0 : Fin D.r → ℤ)) + ∑ i, q.2 i • ((0 : ℤ), (Pi.single i 1 : Fin D.r → ℤ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have : q ∈ Hs := by
    rw [hdec]
    exact add_mem (zsmul_mem h1 _) (sum_mem fun i _ => zsmul_mem (hs i) _)
  exact this.1
end

theorem existsCarryingPolytope_of_forall_specLocalization (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, SpecLocalizationProperties L.valuation) : ExistsCarryingPolytope g := by
  classical
  intro X D P co h M' ν hS he
  have hD := hS.ok
  have hπN : X.L.uniformizerForm ∈ nonunitsIn X.ξ := hS.hyp.set.str.1
  have hπ : X.L.uniformizerForm ∈ X.ξ := hπN.1
  have hπ0 := LocalBlowupConditions.uniformizerForm_ne_zero X
  obtain ⟨M₁, s1⟩ := hS.s1
  have hnor : IsNormal X.ξ := by
    obtain ⟨A, hA, hξA, -⟩ := hS.hyp.set.op.2 X.ξ hS.hyp.set.memY
    exact ((hB X.L.toDiscreteSubfieldOver).pt ⟨A, hA, hξA⟩).2.1
  obtain ⟨N, hNfg, hN⟩ := exists_fg_addSubmonoid_eq_nonneg co.C.r
  set Qb : AddSubmonoid (ℤ × (Fin D.r → ℤ)) := AddSubmonoid.closure (Set.range D.q) with hQb
  have hQfg : Qb.FG := (AddSubmonoid.fg_iff _).2 ⟨_, rfl, Set.finite_range _⟩
  set M : AddSubmonoid (ℤ × (Fin (D.r + co.C.r) → ℤ)) := (Qb.prod N).map (exponentShiftHom D co) with hM
  have hMfg : M.FG := (hQfg.prod hNfg).map _
  have hmem : ∀ p, p ∈ M ↔ p ∈ sharpMonoid D co := by
    intro p
    rw [mem_sharpCone_iff]
    constructor
    · rintro ⟨x, ⟨hq, hw⟩, rfl⟩
      rw [latticeProj_latticeShear]
      refine ⟨baseMonomial_mem_of_mem_closure hD hq, fun i => ?_⟩
      rw [latticeShear_snd_natAdd, sub_add_cancel]
      exact (hN _).1 hw i
    · rintro ⟨h1, h2⟩
      exact ⟨_, ⟨hD.gen _ h1, (hN _).2 h2⟩, latticeShear_latticeProj D co p⟩
  have hl1 := one_le_levelForm_one_zero hD hπ
  have hpr1 : projFirstCoords D co ((1 : ℤ), (0 : Fin (D.r + co.C.r) → ℤ)) = ((1 : ℤ), (0 : Fin D.r → ℤ)) := rfl
  have hprm : projFirstCoords D co ((-1 : ℤ), (0 : Fin (D.r + co.C.r) → ℤ)) = -((1 : ℤ), (0 : Fin D.r → ℤ)) := by
    refine Prod.ext rfl ?_
    funext i; simp [projFirstCoords]
  have hABC : ∀ i, (1 : ℤ) ≤ (P.e : ℤ) * D.ℓ0 ((1 : ℤ), (0 : Fin D.r → ℤ)) * (co.μ i : ℤ) := by
    intro i
    have h1 : (1 : ℤ) ≤ (P.e : ℤ) := by exact_mod_cast he
    have h2 : (1 : ℤ) ≤ (co.μ i : ℤ) := by exact_mod_cast s1.μ_pos i
    have h3 : (1 : ℤ) ≤ (P.e : ℤ) * D.ℓ0 ((1 : ℤ), (0 : Fin D.r → ℤ)) := by nlinarith
    nlinarith
  have k1 : ((1 : ℤ), (0 : Fin (D.r + co.C.r) → ℤ)) ∈ M := by
    rw [hmem, mem_sharpCone_iff, hpr1, baseMonomial_uniformizer]
    refine ⟨hπ, fun i => ?_⟩
    have := hABC i
    show 0 ≤ (0 : ℤ) + weightShift D co _ i
    rw [weightShift]
    nlinarith
  have k2 : ∀ q : ℤ × (Fin (D.r + co.C.r) → ℤ), ∃ n : ℕ, q + n • ((1 : ℤ), (0 : Fin (D.r + co.C.r) → ℤ)) ∈ M := by
    intro q
    obtain ⟨n₁, hn₁⟩ := exists_baseMonomial_mul_pow_mem hD hπ (projFirstCoords D co q)
    set b : Fin co.C.r → ℤ := fun i => q.2 (Fin.natAdd _ i) + weightShift D co (projFirstCoords D co q) i with hb
    set n₂ : ℕ := ∑ i, (b i).natAbs with hn₂
    refine ⟨n₁ + n₂, ?_⟩
    rw [hmem, mem_sharpCone_iff, latticeProj_add, latticeProj_nsmul, hpr1, baseMonomial_add hD, baseMonomial_nsmul hD, baseMonomial_uniformizer]
    refine ⟨by rw [pow_add, ← mul_assoc]; exact mul_mem hn₁ (pow_mem hπ _), fun i => ?_⟩
    rw [shiftWeight_add, shiftWeight_nsmul]
    have h3 : (q + (n₁ + n₂) • ((1 : ℤ), (0 : Fin (D.r + co.C.r) → ℤ))).2 (Fin.natAdd _ i) = q.2 (Fin.natAdd _ i) := by simp
    rw [h3]
    have h4 : (b i).natAbs ≤ n₂ := Finset.single_le_sum (f := fun i => (b i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h5 : -(n₂ : ℤ) ≤ b i := by
      have : -((b i).natAbs : ℤ) ≤ b i := by rw [Int.natCast_natAbs]; exact neg_abs_le _
      have h4' : ((b i).natAbs : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast h4
      linarith
    have h6 := hABC i
    have h7 : (0 : ℤ) ≤ ((n₁ + n₂ : ℕ) : ℤ) := Int.natCast_nonneg _
    have h8 : ((n₁ + n₂ : ℕ) : ℤ) ≤ ((n₁ + n₂ : ℕ) : ℤ) * weightShift D co ((1 : ℤ), (0 : Fin D.r → ℤ)) i := by
      rw [weightShift]; nlinarith
    have h9 : (n₂ : ℤ) ≤ ((n₁ + n₂ : ℕ) : ℤ) := by push_cast; linarith [Int.natCast_nonneg n₁]
    have hbi : b i = q.2 (Fin.natAdd _ i) + weightShift D co (projFirstCoords D co q) i := rfl
    linarith
  have k3 : ∀ n : ℕ, 0 < n → n • ((-1 : ℤ), (0 : Fin (D.r + co.C.r) → ℤ)) ∉ M := by
    intro n hn hp
    rw [hmem, mem_sharpCone_iff, latticeProj_nsmul, hprm, baseMonomial_nsmul hD, MonomialData.monomial, laurentMonomial_neg, laurentMonomial_uniformizer] at hp
    apply hπN.2
    refine ⟨hπ, hπ0, ?_⟩
    have h3 : X.L.uniformizerForm⁻¹ = X.L.uniformizerForm ^ (n - 1) * X.L.uniformizerForm⁻¹ ^ n := by
      obtain ⟨p', rfl⟩ : ∃ p', n = p' + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ X.L.uniformizerForm⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hπ0, one_pow, one_mul]
    rw [h3]
    exact mul_mem (pow_mem hπ _) hp.1
  obtain ⟨m, t, hm, ht⟩ := saturationIsPolytopeMonoid g g.E₀ X.L.toDiscreteSubfieldOver (D.r + co.C.r) M hMfg k1 k2 k3
  refine ⟨m, t, hm, fun u n a hu => (ht u n a hu).trans ⟨?_, fun hp => ⟨1, one_pos, by rw [one_smul]; exact (hmem _).2 hp⟩⟩⟩
  rintro ⟨c, hc, hp⟩
  rw [hmem, mem_sharpCone_iff, latticeProj_nsmul, baseMonomial_nsmul hD] at hp
  rw [mem_sharpCone_iff]
  refine ⟨hnor _ (IsIntegral.of_pow hc (isIntegral_algebraMap (R := X.ξ) (A := X.L.FormField) (x := ⟨_, hp.1⟩))), fun i => ?_⟩
  have h2 := hp.2 i
  rw [shiftWeight_nsmul] at h2
  have h3 : (c • ((n, a) : ℤ × (Fin (D.r + co.C.r) → ℤ))).2 (Fin.natAdd _ i) = c * a (Fin.natAdd _ i) := by simp
  rw [h3, ← mul_add] at h2
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hc)).1 h2

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
