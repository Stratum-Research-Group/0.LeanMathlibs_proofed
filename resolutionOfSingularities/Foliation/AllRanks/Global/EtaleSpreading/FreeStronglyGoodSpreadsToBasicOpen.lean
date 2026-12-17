import Foliation.AllRanks.Global.EtaleSpreading.LogTangentStalkBridge
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodGeneralization

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts IsLocalRing Classical Local.GoodLocus

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isStronglyGood_congr_subalgebra (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {S T : Subalgebra k E} (h : S = T)
    {ι : Type*} (x : ι → E) (hxS : ∀ i, x i ∈ S) (hxT : ∀ i, x i ∈ T) [IsLocalRing S] [IsLocalRing T] :
    IsStronglyGood (logFoliationOn K F S (fun i => (⟨x i, hxS i⟩ : S))) ↔ IsStronglyGood (logFoliationOn K F T (fun i => (⟨x i, hxT i⟩ : T))) := by
  subst h; rfl

theorem awayE_le_locAt (B : Subalgebra k E) (h : B) (Q : Ideal B) (hQ : Q.IsPrime) (hhQ : h ∉ Q) :
    InvariantIdeals.awayIn B (h : E) ≤ localizationAt B Q := by
  refine Algebra.adjoin_le ?_
  rintro z (hz | hz)
  · exact Local.Slicing.le_localizationAt B Q hQ hz
  · rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact (Local.Slicing.mem_localizationAt_iff B Q hQ _).2 ⟨1, h, hhQ, by simp⟩

theorem locAt_comap_maximalIdeal_eq (B C : Subalgebra k E) (hBC : B ≤ C) (Q : Ideal B) (hQ : Q.IsPrime) (hCQ : C ≤ localizationAt B Q)
    [IsLocalRing (localizationAt B Q)] :
    localizationAt C ((maximalIdeal (localizationAt B Q)).comap (Subalgebra.inclusion hCQ).toRingHom) = localizationAt B Q := by
  haveI : ((maximalIdeal (localizationAt B Q)).comap (Subalgebra.inclusion hCQ).toRingHom).IsPrime := Ideal.comap_isPrime _ _
  apply le_antisymm
  · intro z hz
    obtain ⟨c, d, hd, rfl⟩ := (Local.Slicing.mem_localizationAt_iff C _ inferInstance _).1 hz
    have hdu : IsUnit (Subalgebra.inclusion hCQ d) := by
      by_contra hn
      exact hd ((mem_maximalIdeal _).2 hn)
    obtain ⟨-, hdi⟩ := Local.Slicing.ne_zero_and_inv_mem_of_isUnit hdu
    rw [div_eq_mul_inv]
    exact mul_mem (hCQ c.2) hdi
  · intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (Local.Slicing.mem_localizationAt_iff B Q hQ _).1 hz
    refine (Local.Slicing.mem_localizationAt_iff C _ inferInstance _).2 ⟨⟨a, hBC a.2⟩, ⟨b, hBC b.2⟩, fun hbQ => hb ?_, rfl⟩
    have : (⟨(b : E), Local.Slicing.le_localizationAt B Q hQ b.2⟩ : localizationAt B Q) ∈ maximalIdeal (localizationAt B Q) := hbQ
    exact (Local.Uniformization.mem_maximalIdeal_locAt_iff hQ b).1 this

theorem locAt_awayE_eq_locAt_comap' (B : Subalgebra k E) (h : B) (hh0 : (h : E) ≠ 0) (Q' : Ideal (InvariantIdeals.awayIn B (h : E)))
    (hQ' : Q'.IsPrime) (Q'' : Ideal B) (hQ''P : Q''.IsPrime)
    (hmem : ∀ b : B, b ∈ Q'' ↔ (⟨(b : E), KummerCharts.le_awayIn B (h : E) b.2⟩ : InvariantIdeals.awayIn B (h : E)) ∈ Q') :
    localizationAt (InvariantIdeals.awayIn B (h : E)) Q' = localizationAt B Q'' := by
  have hBC := KummerCharts.le_awayIn B (h : E)
  have hhi : (h : E)⁻¹ ∈ InvariantIdeals.awayIn B (h : E) := Algebra.subset_adjoin (Or.inr rfl)
  have hhQ' : (⟨(h : E), hBC h.2⟩ : InvariantIdeals.awayIn B (h : E)) ∉ Q' := by
    intro hm
    apply hQ'.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (⟨(h : E)⁻¹, hhi⟩ : InvariantIdeals.awayIn B (h : E)) * ⟨(h : E), hBC h.2⟩ = 1 :=
      Subtype.ext (inv_mul_cancel₀ hh0)
    rw [← this]
    exact Q'.mul_mem_left _ hm
  have hhQ'' : h ∉ Q'' := fun hm => hhQ' ((hmem h).1 hm)
  apply le_antisymm
  · intro z hz
    obtain ⟨c, d, hd, rfl⟩ := (Local.Slicing.mem_localizationAt_iff _ Q' hQ' _).1 hz
    obtain ⟨a, ha⟩ := InvariantIdeals.exists_pow_mul_mem_of_mem_awayIn B h.2 c c.2
    obtain ⟨b, hb⟩ := InvariantIdeals.exists_pow_mul_mem_of_mem_awayIn B h.2 d d.2
    let c0 : B := ⟨(h : E) ^ a * c, ha⟩
    let d0 : B := ⟨(h : E) ^ b * d, hb⟩
    have hd0Q : d0 ∉ Q'' := by
      intro hm
      have hm' := (hmem d0).1 hm
      have e : (⟨(d0 : E), hBC d0.2⟩ : InvariantIdeals.awayIn B (h : E)) = ⟨(h : E), hBC h.2⟩ ^ b * d :=
        Subtype.ext (by push_cast; rfl)
      rw [e] at hm'
      rcases hQ'.mem_or_mem hm' with h1 | h1
      · exact hhQ' (hQ'.mem_of_pow_mem _ h1)
      · exact hd h1
    let num : B := c0 * h ^ b
    let den : B := d0 * h ^ a
    have hden : den ∉ Q'' := by
      intro hm
      rcases hQ''P.mem_or_mem hm with h1 | h1
      · exact hd0Q h1
      · exact hhQ'' (hQ''P.mem_of_pow_mem _ h1)
    refine (Local.Slicing.mem_localizationAt_iff B Q'' hQ''P _).2 ⟨num, den, hden, ?_⟩
    have hd0 : (d : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime _ Q' hQ' hd
    have hhE : (h : E) ^ a ≠ 0 := pow_ne_zero _ hh0
    have hhE' : (h : E) ^ b ≠ 0 := pow_ne_zero _ hh0
    simp only [num, den, c0, d0, Subalgebra.coe_mul, Subalgebra.coe_pow]
    field_simp
  · intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (Local.Slicing.mem_localizationAt_iff B Q'' hQ''P _).1 hz
    exact (Local.Slicing.mem_localizationAt_iff _ Q' hQ' _).2
      ⟨⟨a, hBC a.2⟩, ⟨b, hBC b.2⟩, fun hm => hb ((hmem b).2 hm), rfl⟩

theorem moduleFinite_logTangentInE [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (B : Subalgebra k E) [IsNoetherianRing B] (hKB : K ≤ InvariantIdeals.fractionFieldIn B)
    {N : ℕ} {g : Fin N → E} (hg : Algebra.adjoin k (Set.range g) = B) {ι : Type*} (x : ι → E) :
    Module.Finite B (logTangentInE K F B x) := by
  have hgB : ∀ l, g l ∈ B := fun l => hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  let Φ : logTangentInE K F B x →ₗ[B] (Fin N → B) :=
    { toFun := fun θ l => ⟨θ.1 (g l), θ.2.2.1 _ (hgB l)⟩
      map_add' := fun θ η => funext fun l => Subtype.ext (by
        show (θ.1 + η.1) (g l) = θ.1 (g l) + η.1 (g l)
        rw [Derivation.add_apply])
      map_smul' := fun c θ => funext fun l => Subtype.ext (by
        show ((c • θ.1 : Derivation k E E)) (g l) = (c : E) * θ.1 (g l)
        rw [subalgebra_smul_derivation_eq, Derivation.smul_apply, smul_eq_mul]) }
  have hinj : Function.Injective Φ := by
    intro θ η he
    apply Subtype.ext
    apply InvariantIdeals.derivation_ext_of_agree_on_chart K hK B hKB
    intro z hz
    rw [← hg] at hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨l, rfl⟩ := hy
      exact congrArg Subtype.val (congrFun he l)
    | algebraMap c => rw [Derivation.map_algebraMap, Derivation.map_algebraMap]
    | add y w _ _ h1 h2 => rw [map_add, map_add, h1, h2]
    | mul y w _ _ h1 h2 => rw [Derivation.leibniz, Derivation.leibniz, h1, h2]
  exact Module.Finite.of_injective Φ hinj

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem exists_basicOpen_isFreeStronglyGoodAt [CharZero k] [IsAlgClosed k] (K : IntermediateField k E) [hKE : Algebra.IsAlgebraic K E]
    (F : Submodule K (Derivation k K K)) (hF : ∀ X ∈ F, ∀ Y ∈ F, ⁅X, Y⁆ ∈ F)
    (B : Subalgebra k E) (hfg : B.FG) (hfr : ∀ z ∈ K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b)
    {ι : Type} [Fintype ι] (x : ι → E) (hxB : ∀ i, x i ∈ B) (P : Ideal B) [hP : P.IsPrime]
    (fR : B) (hfRP : fR ∉ P) (hreg : ∀ Q : Ideal B, Q.IsPrime → fR ∉ Q → IsRegularLocalRing (localizationAt B Q))
    (hGG : IsFreeStronglyGoodAt K F (localizationAt B P) (fun i => (⟨x i, Local.Slicing.le_localizationAt B P hP (hxB i)⟩ : localizationAt B P))) :
    ∃ f : B, f ∉ P ∧ ∀ Q : Ideal B, ∀ hQ : Q.IsPrime, f ∉ Q →
      IsFreeStronglyGoodAt K F (localizationAt B Q) (fun i => (⟨x i, Local.Slicing.le_localizationAt B Q hQ (hxB i)⟩ : localizationAt B Q)) := by
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨N, g, hg⟩ := exists_adjoin_range_eq B hfg
  have hgB : ∀ l, g l ∈ B := fun l => hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  have hBO : B ≤ localizationAt B P := Local.Slicing.le_localizationAt B P hP
  have hfrS : ∀ S : Subalgebra k E, B ≤ S → ∀ z ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b := by
    intro S hS z hz
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr z hz
    exact ⟨a, hS ha, b, hS hb, hb0, e⟩
  have hKS : ∀ S : Subalgebra k E, B ≤ S → K ≤ InvariantIdeals.fractionFieldIn S := fun S hS => le_fracE_of_fraction K S (hfrS S hS)
  have hxO : ∀ i, x i ∈ localizationAt B P := fun i => hBO (hxB i)

  obtain ⟨_, hfree, hfin, hsg⟩ := hGG
  let eqP := logTangentRestrictEquiv K F hKE (localizationAt B P) x hxO (hKS _ hBO)
  haveI : Module.Free (localizationAt B P) (logTangentInE K F (localizationAt B P) x) := Module.Free.of_equiv eqP.symm
  haveI : Module.Finite (localizationAt B P) (logTangentInE K F (localizationAt B P) x) := Module.Finite.equiv eqP.symm
  let κ := Module.Free.ChooseBasisIndex (localizationAt B P) (logTangentInE K F (localizationAt B P) x)
  let bP := Module.Free.chooseBasis (localizationAt B P) (logTangentInE K F (localizationAt B P) x)
  let ze : κ → Derivation k E E := fun j => (bP j : Derivation k E E)
  have hzeP : ∀ j, ze j ∈ logTangentInE K F (localizationAt B P) x := fun j => (bP j).2
  have hindP : ∀ a : κ → E, (∀ j, a j ∈ localizationAt B P) → ∑ j, a j • ze j = 0 → ∀ j, a j = 0 := by
    intro a ha h0 j
    have hli := bP.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun j => ⟨a j, ha j⟩) (Subtype.ext (by simpa [Submodule.coe_sum, subalgebra_smul_derivation_eq, ze] using h0)) j
    exact congrArg Subtype.val this
  have hindB : ∀ a : κ → E, (∀ j, a j ∈ B) → ∑ j, a j • ze j = 0 → ∀ j, a j = 0 :=
    fun a ha => hindP a (fun j => hBO (ha j))
  have hexp : ∀ θ (hθ : θ ∈ logTangentInE K F (localizationAt B P) x), θ = ∑ j, ((bP.repr ⟨θ, hθ⟩ j : localizationAt B P) : E) • ze j := by
    intro θ hθ
    have h1 : (∑ j, ((bP.repr ⟨θ, hθ⟩ j • bP j : logTangentInE K F (localizationAt B P) x) : Derivation k E E)) = θ := by
      rw [← Submodule.coe_sum, bP.sum_repr]
    refine h1.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Submodule.coe_smul, subalgebra_smul_derivation_eq]

  haveI := moduleFinite_logTangentInE K hKE F B (hKS B le_rfl) hg x
  obtain ⟨M, τ0, hτ0⟩ := Module.Finite.exists_fin (R := B) (M := logTangentInE K F B x)
  let τ : Fin M → Derivation k E E := fun m => (τ0 m : Derivation k E E)
  have hτ : ∀ θ ∈ logTangentInE K F B x, ∃ b : Fin M → E, (∀ m, b m ∈ B) ∧ θ = ∑ m, b m • τ m := by
    intro θ hθ
    have hmem : (⟨θ, hθ⟩ : logTangentInE K F B x) ∈ Submodule.span B (Set.range τ0) := by rw [hτ0]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hmem
    refine ⟨fun m => (c m : E), fun m => (c m).2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [Submodule.coe_sum, subalgebra_smul_derivation_eq, τ] using this.symm

  have hτP : ∀ m, τ m ∈ logTangentInE K F (localizationAt B P) x := fun m => logTangentInE_le_locAt K F B hg P hP (τ0 m).2
  let c : Fin M → κ → E := fun m j => ((bP.repr ⟨τ m, hτP m⟩ j : localizationAt B P) : E)
  have hcP : ∀ m j, c m j ∈ localizationAt B P := fun m j => SetLike.coe_mem _
  have hτc : ∀ m, τ m = ∑ j, c m j • ze j := fun m => hexp (τ m) (hτP m)

  choose w hwP hw using fun j => (hzeP j).2.2
  have hzegP : ∀ j l, ze j (g l) ∈ localizationAt B P := fun j l => (hzeP j).2.1 _ (hBO (hgB l))
  let zz : (κ × Fin N) ⊕ ((κ × ι) ⊕ (Fin M × κ)) → localizationAt B P :=
    Sum.elim (fun jl => ⟨ze jl.1 (g jl.2), hzegP jl.1 jl.2⟩)
      (Sum.elim (fun ji => ⟨w ji.1 ji.2, hwP ji.1 ji.2⟩) (fun mj => ⟨c mj.1 mj.2, hcP mj.1 mj.2⟩))
  obtain ⟨s, hsP, α, hα⟩ := Local.Uniformization.exists_common_denominator_locAt hP zz
  have hs0 : (s : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B P hP hsP
  have hfR0 : (fR : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B P hP hfRP
  have hsg1 : ∀ j l, (s : E) * ze j (g l) ∈ B := fun j l => by
    have := hα (Sum.inl (j, l)); simp only [zz, Sum.elim_inl] at this; rw [← this]; exact (α _).2
  have hsw : ∀ j i, (s : E) * w j i ∈ B := fun j i => by
    have := hα (Sum.inr (Sum.inl (j, i))); simp only [zz, Sum.elim_inr, Sum.elim_inl] at this
    rw [← this]; exact (α _).2
  have hsc : ∀ m j, (s : E) * c m j ∈ B := fun m j => by
    have := hα (Sum.inr (Sum.inr (m, j))); simp only [zz, Sum.elim_inr] at this
    rw [← this]; exact (α _).2

  let h : B := fR * s
  have hhP : h ∉ P := fun hm => (hP.mem_or_mem hm).elim hfRP hsP
  have hh0 : (h : E) ≠ 0 := by
    show (fR : E) * (s : E) ≠ 0
    exact mul_ne_zero hfR0 hs0
  set C := InvariantIdeals.awayIn B (h : E) with hCdef
  have hBC : B ≤ C := KummerCharts.le_awayIn B (h : E)
  have hhi : (h : E)⁻¹ ∈ C := Algebra.subset_adjoin (Or.inr rfl)
  have hsi : (s : E)⁻¹ ∈ C := by
    have e : (s : E)⁻¹ = (fR : E) * (h : E)⁻¹ := by
      show (s : E)⁻¹ = (fR : E) * ((fR : E) * (s : E))⁻¹
      field_simp
    rw [e]; exact mul_mem (hBC fR.2) hhi
  have hCfg : C.FG := InvariantIdeals.awayIn_fg B hfg (h : E)
  have hinvS : ∀ S : Subalgebra k E, (s : E)⁻¹ ∈ S → ∀ z, (s : E) * z ∈ S → z ∈ S := by
    intro S hsS z hz
    have : z = (s : E)⁻¹ * ((s : E) * z) := by rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [this]; exact mul_mem hsS hz
  have hsze_B : ∀ j, ∀ y ∈ B, ((s : E) • ze j) y ∈ B := by
    intro j y hy
    rw [← hg] at hy
    refine derivation_mapsTo_adjoin_of_gens B ((s : E) • ze j) hg.le (fun l => ?_) y hy
    rw [Derivation.smul_apply, smul_eq_mul]; exact hsg1 j l
  have hzeC : ∀ j, ze j ∈ logTangentInE K F C x := by
    intro j
    refine ⟨(hzeP j).1, fun y hy => ?_, fun i => ⟨w j i, hinvS C hsi _ (hBC (hsw j i)), hw j i⟩⟩
    have h1 := InvariantIdeals.derivation_mapsTo_awayE (hsze_B j) h.2 hh0 y hy
    rw [Derivation.smul_apply, smul_eq_mul] at h1
    exact hinvS C hsi _ h1
  have hcC : ∀ m j, c m j ∈ C := fun m j => hinvS C hsi _ (hBC (hsc m j))
  have hdenC : ∀ z ∈ C, ∃ t ∈ B, t ≠ 0 ∧ t⁻¹ ∈ C ∧ t * z ∈ B := by
    intro z hz
    obtain ⟨a, ha⟩ := InvariantIdeals.exists_pow_mul_mem_of_mem_awayIn B h.2 z hz
    exact ⟨(h : E) ^ a, pow_mem h.2 a, pow_ne_zero _ hh0, by rw [← inv_pow]; exact pow_mem hhi a, ha⟩
  obtain ⟨hfreeC, hfinC⟩ := logTangentInE_common_basis K F B C hBC hg x hxB ze τ c hindB hτ hτc hzeC hcC hdenC
  have hxC : ∀ i, x i ∈ C := fun i => hBC (hxB i)
  let eqC := logTangentRestrictEquiv K F hKE C x hxC (hKS C hBC)

  have hfreeQ : ∀ Q : Ideal B, ∀ hQ : Q.IsPrime, h ∉ Q →
      Module.Free (localizationAt B Q) (logFoliationOn K F (localizationAt B Q) (fun i => (⟨x i, Local.Slicing.le_localizationAt B Q hQ (hxB i)⟩ : localizationAt B Q))) ∧
      Module.Finite (localizationAt B Q) (logFoliationOn K F (localizationAt B Q) (fun i => (⟨x i, Local.Slicing.le_localizationAt B Q hQ (hxB i)⟩ : localizationAt B Q))) := by
    intro Q hQ hhQ
    have hBQ := Local.Slicing.le_localizationAt B Q hQ
    have hCQ := awayE_le_locAt B h Q hQ hhQ
    have hsQ : s ∉ Q := fun hm => hhQ (Q.mul_mem_left _ hm)
    have hzeQ : ∀ j, ze j ∈ logTangentInE K F (localizationAt B Q) x := by
      intro j
      refine ⟨(hzeP j).1, fun y hy => ?_, fun i => ⟨w j i, hCQ (hinvS C hsi _ (hBC (hsw j i))), hw j i⟩⟩
      have hgl : ∀ l, ∃ v ∈ (⊤ : Ideal (localizationAt B Q)), ze j (g l) = (v : E) := by
        intro l
        refine ⟨⟨ze j (g l), (Local.Slicing.mem_localizationAt_iff B Q hQ _).2 ⟨⟨_, hsg1 j l⟩, s, hsQ, ?_⟩⟩, trivial, rfl⟩
        show ze j (g l) = ((s : E) * ze j (g l)) / (s : E)
        field_simp
      obtain ⟨v, -, hv⟩ := Local.Uniformization.derivation_mem_ideal_of_generators hg hQ ⊤ (ze j) hgl y hy
      rw [hv]; exact v.2
    have hdenQ : ∀ z ∈ localizationAt B Q, ∃ t ∈ B, t ≠ 0 ∧ t⁻¹ ∈ localizationAt B Q ∧ t * z ∈ B := by
      intro z hz
      obtain ⟨a, b, hb, rfl⟩ := (Local.Slicing.mem_localizationAt_iff B Q hQ _).1 hz
      have hb0 : (b : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hb
      refine ⟨b, b.2, hb0, (Local.Slicing.mem_localizationAt_iff B Q hQ _).2 ⟨1, b, hb, by simp⟩, ?_⟩
      rw [mul_div_cancel₀ _ hb0]; exact a.2
    obtain ⟨hfr1, hfi1⟩ := logTangentInE_common_basis K F B (localizationAt B Q) hBQ hg x hxB ze τ c hindB hτ hτc hzeQ
      (fun m j => hCQ (hcC m j)) hdenQ
    let eqQ := logTangentRestrictEquiv K F hKE (localizationAt B Q) x (fun i => hBQ (hxB i)) (hKS _ hBQ)
    exact ⟨Module.Free.of_equiv eqQ, Module.Finite.equiv eqQ⟩

  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hCfg
  have hregC : ∀ (Q' : Ideal C) [Q'.IsPrime], IsRegularLocalRing (Localization.AtPrime Q') := by
    intro Q' hQ'
    let Q'' : Ideal B := Q'.comap (Subalgebra.inclusion (KummerCharts.le_awayIn B (h : E))).toRingHom
    have hQ''P : Q''.IsPrime := Ideal.comap_isPrime _ _
    have e := locAt_awayE_eq_locAt_comap' B h hh0 Q' hQ' Q'' hQ''P (fun b => Iff.rfl)
    have hfRQ : fR ∉ Q'' := by
      intro hm
      have hm' : (⟨(fR : E), hBC fR.2⟩ : C) ∈ Q' := hm
      have hhm : (⟨(h : E), hBC h.2⟩ : C) ∈ Q' := by
        have e2 : (⟨(h : E), hBC h.2⟩ : C) = ⟨(fR : E), hBC fR.2⟩ * ⟨(s : E), hBC s.2⟩ := Subtype.ext rfl
        rw [e2]; exact Q'.mul_mem_right _ hm'
      apply hQ'.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (⟨(h : E)⁻¹, hhi⟩ : C) * ⟨(h : E), hBC h.2⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hh0)
      rw [← this]; exact Q'.mul_mem_left _ hhm
    haveI hr : IsRegularLocalRing (localizationAt B Q'') := hreg Q'' hQ''P hfRQ
    have hr' : IsRegularLocalRing (localizationAt C Q') := by rw [e]; exact hr
    exact IsRegularLocalRing.of_ringEquiv (localizationEquivLocAt C Q').symm.toRingEquiv
  have hinvC : IsInvolutive (logFoliationOn K F C (fun i => (⟨x i, hxC i⟩ : C))) :=
    Local.Slicing.isInvolutive_logFoliationOn K F (fun θ hθ η hη => Local.Slicing.lie_mem_extendedFoliation hF hθ hη) C _
  have hfreeTC : Module.Free C (logFoliationOn K F C (fun i => (⟨x i, hxC i⟩ : C))) := Module.Free.of_equiv eqC
  have hfinTC : Module.Finite C (logFoliationOn K F C (fun i => (⟨x i, hxC i⟩ : C))) := Module.Finite.equiv eqC

  have hCP := awayE_le_locAt B h P hP hhP
  haveI : IsLocalRing (localizationAt B P) := Local.Slicing.isLocalRing_localizationAt B P hP
  set P' := (maximalIdeal (localizationAt B P)).comap (Subalgebra.inclusion hCP).toRingHom with hP'def
  haveI hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have eP := locAt_comap_maximalIdeal_eq B C hBC P hP hCP
  haveI : IsLocalRing (localizationAt C P') := Local.Slicing.isLocalRing_localizationAt C P' hP'
  have hsgP' : IsStronglyGood (Statement.localizeDerivationModule (logFoliationOn K F C (fun i => (⟨x i, hxC i⟩ : C))) P') := by
    rw [isStronglyGood_localizeDerivationModule_iff_isStronglyGood_TTO_locAt K F C hCfg P' x hxC]
    exact (isStronglyGood_congr_subalgebra K F eP x _ hxO).2 hsg
  obtain ⟨ga, hgaP', hga⟩ := sgLocus_isOpen k C hregC _ hfreeTC hfinTC hinvC P' hsgP'

  obtain ⟨a, ha⟩ := InvariantIdeals.exists_pow_mul_mem_of_mem_awayIn B h.2 ga ga.2
  let g0 : B := ⟨(h : E) ^ a * ga, ha⟩

  have hga_iff : ∀ Q : Ideal B, ∀ hQ : Q.IsPrime, ∀ hhQ : h ∉ Q, ∀ _ : IsLocalRing (localizationAt B Q),
      (ga ∉ (maximalIdeal (localizationAt B Q)).comap (Subalgebra.inclusion (awayE_le_locAt B h Q hQ hhQ)).toRingHom ↔
        g0 ∉ Q) := by
    intro Q hQ hhQ _
    have hCQ := awayE_le_locAt B h Q hQ hhQ
    have hBQ := Local.Slicing.le_localizationAt B Q hQ
    have hhm : (⟨(h : E), hBQ h.2⟩ : localizationAt B Q) ∉ maximalIdeal (localizationAt B Q) :=
      fun hm => hhQ ((Local.Uniformization.mem_maximalIdeal_locAt_iff hQ h).1 hm)
    have e : (⟨(g0 : E), hBQ g0.2⟩ : localizationAt B Q) = ⟨(h : E), hBQ h.2⟩ ^ a * Subalgebra.inclusion hCQ ga :=
      Subtype.ext (by push_cast; rfl)
    have hmp := (maximalIdeal.isMaximal (localizationAt B Q)).isPrime
    constructor
    · intro hn hg0
      apply hn
      show Subalgebra.inclusion hCQ ga ∈ maximalIdeal (localizationAt B Q)
      have h1 : (⟨(g0 : E), hBQ g0.2⟩ : localizationAt B Q) ∈ maximalIdeal (localizationAt B Q) := (Local.Uniformization.mem_maximalIdeal_locAt_iff hQ g0).2 hg0
      rw [e] at h1
      rcases hmp.mem_or_mem h1 with h2 | h2
      · exact absurd (hmp.mem_of_pow_mem _ h2) hhm
      · exact h2
    · intro hn hm
      apply hn
      have hm' : Subalgebra.inclusion hCQ ga ∈ maximalIdeal (localizationAt B Q) := hm
      have h1 : (⟨(g0 : E), hBQ g0.2⟩ : localizationAt B Q) ∈ maximalIdeal (localizationAt B Q) := by
        rw [e]; exact Ideal.mul_mem_left _ _ hm'
      exact (Local.Uniformization.mem_maximalIdeal_locAt_iff hQ g0).1 h1
  have hg0P : g0 ∉ P := (hga_iff P hP hhP inferInstance).1 hgaP'
  refine ⟨h * g0, fun hm => (hP.mem_or_mem hm).elim hhP hg0P, fun Q hQ hfQ => ?_⟩
  have hhQ : h ∉ Q := fun hm => hfQ (Q.mul_mem_right _ hm)
  have hg0Q : g0 ∉ Q := fun hm => hfQ (Q.mul_mem_left _ hm)
  haveI : IsLocalRing (localizationAt B Q) := Local.Slicing.isLocalRing_localizationAt B Q hQ
  have hCQ := awayE_le_locAt B h Q hQ hhQ
  set Q' := (maximalIdeal (localizationAt B Q)).comap (Subalgebra.inclusion hCQ).toRingHom with hQ'def
  haveI hQ' : Q'.IsPrime := Ideal.comap_isPrime _ _
  haveI : IsLocalRing (localizationAt C Q') := Local.Slicing.isLocalRing_localizationAt C Q' hQ'
  have hgaQ : ga ∉ Q' := (hga_iff Q hQ hhQ inferInstance).2 hg0Q
  have hsgQ := hga Q' hgaQ
  rw [isStronglyGood_localizeDerivationModule_iff_isStronglyGood_TTO_locAt K F C hCfg Q' x hxC] at hsgQ
  have eQ := locAt_comap_maximalIdeal_eq B C hBC Q hQ hCQ
  obtain ⟨hfrQ, hfiQ⟩ := hfreeQ Q hQ hhQ
  exact ⟨inferInstance, hfrQ, hfiQ, (isStronglyGood_congr_subalgebra K F eQ x _ _).1 hsgQ⟩

end Foliation.AllRanks.Global.EtaleSpreading
