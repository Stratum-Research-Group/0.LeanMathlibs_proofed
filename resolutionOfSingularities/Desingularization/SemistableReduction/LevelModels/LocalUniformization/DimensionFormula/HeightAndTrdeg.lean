import Mathlib

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.DimensionFormula

universe u

theorem trdeg_fractionRing (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A] :
    Algebra.trdeg k (FractionRing A) = Algebra.trdeg k A := by
  have h1 : Algebra.trdeg A (FractionRing A) = 0 := by
    have : Algebra.IsAlgebraic A (FractionRing A) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    exact trdeg_eq_zero
  have := trdeg_add_eq k A (A := FractionRing A)
  rw [h1, add_zero] at this
  exact this.symm

theorem trdeg_eq_of_isIntegral (k B A : Type u) [Field k] [CommRing B] [CommRing A] [IsDomain B]
    [IsDomain A] [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] :
    Algebra.trdeg k A = Algebra.trdeg k B := by
  have h1 : Algebra.trdeg B A = 0 := by
    have : Algebra.IsAlgebraic B A := Algebra.IsIntegral.isAlgebraic
    exact trdeg_eq_zero
  have := trdeg_add_eq k B (A := A)
  rw [h1, add_zero] at this
  exact this.symm

theorem trdeg_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    Algebra.trdeg k (MvPolynomial (Fin s) k) = s := by
  simp

theorem ringKrullDim_eq_of_isIntegral (B A : Type*) [CommRing B] [CommRing A] [Algebra B A]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] : ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B A)) ?_
    intro I J h
    have := Ideal.IsIntegral.comap_lt_comap (R := B) h
    exact this
  · refine iSup_le fun l => ?_
    obtain ⟨⟨P, hP, hPl⟩⟩ := (inferInstance : Nonempty (l.head.asIdeal.primesOver A))
    obtain ⟨L, hlen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L

theorem height_add_ringKrullDim_quotient_le {R : Type*} [CommRing R] (q : Ideal R)
    [hq : q.IsPrime] : (q.height : WithBot ℕ∞) + ringKrullDim (R ⧸ q) ≤ ringKrullDim R := by
  set x : PrimeSpectrum R := ⟨q, hq⟩
  have e1 : ringKrullDim (R ⧸ q) = (Order.coheight x : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
    have : PrimeSpectrum.zeroLocus (q : Set R) = Set.Ici x := by
      ext p
      simp [PrimeSpectrum.mem_zeroLocus, x, ← PrimeSpectrum.asIdeal_le_asIdeal]
    rw [this]
  have e2 : q.height = Order.height x := PrimeSpectrum.height_eq_orderHeight x
  rw [e1, e2, ← WithBot.coe_add]
  have : Nonempty (PrimeSpectrum R) := ⟨x⟩
  rw [ringKrullDim, Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) x)

theorem height_map_quotient_add_one_le {R : Type*} [CommRing R] [IsDomain R] (q1 q : Ideal R)
    [q1.IsPrime] [hq : q.IsPrime] (h1 : q1 ≠ ⊥) (hle : q1 ≤ q) :
    (q.map (Ideal.Quotient.mk q1)).height + 1 ≤ q.height := by
  have hy : (q.map (Ideal.Quotient.mk q1)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  set y : PrimeSpectrum (R ⧸ q1) := ⟨_, hy⟩
  let g : PrimeSpectrum (R ⧸ q1) → PrimeSpectrum R := PrimeSpectrum.comap (Ideal.Quotient.mk q1)
  have hg : StrictMono g := RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective
  let b : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hb : ∀ z, b < g z := fun z => by
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr h1) ?_
    intro r hr
    change Ideal.Quotient.mk q1 r ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact z.asIdeal.zero_mem
  let f : WithBot (PrimeSpectrum (R ⧸ q1)) → PrimeSpectrum R := fun a => WithBot.recBotCoe b g a
  have hf : StrictMono f := by
    intro a c hac
    induction a using WithBot.recBotCoe with
    | bot =>
      induction c using WithBot.recBotCoe with
      | bot => exact absurd hac (lt_irrefl _)
      | coe c => exact hb c
    | coe a =>
      induction c using WithBot.recBotCoe with
      | bot => exact absurd hac (not_lt_bot)
      | coe c => exact hg (WithBot.coe_lt_coe.mp hac)
  have hgy : g y = ⟨q, hq⟩ := by
    ext1
    change Ideal.comap (Ideal.Quotient.mk q1) (q.map (Ideal.Quotient.mk q1)) = q
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hle]
  have := Order.height_le_height_apply_of_strictMono f hf (y : WithBot _)
  rw [Order.height_coe_withBot] at this
  rw [PrimeSpectrum.height_eq_orderHeight y, PrimeSpectrum.height_eq_orderHeight ⟨q, hq⟩, ← hgy]
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.DimensionFormula
