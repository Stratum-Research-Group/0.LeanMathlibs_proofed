import Foliation.AllRanks.Local.Uniformization.GenericSpreading

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing Statement.RationalCharts GoodLocus Slicing

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ggAtSpreads_of_regularBoundarySpreads (hReg : RegularBoundarySpreads.{u}) : GGAtSpreads.{u} := by
  intro k E _ _ _ _ K _ F hF B hfg hfr P hP hreg r x x' hx' ⟨_, hfree, hfin, s, c, X, f, a, hXi, hfc, ha, hNN⟩
  classical
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨N, g, hg⟩ : ∃ (N : ℕ) (g : Fin N → E), Algebra.adjoin k (Set.range g) = B := by
    obtain ⟨t, ht⟩ := hfg
    exact ⟨t.card, fun l => t.equivFin.symm l, by
      rw [← ht]; congr 1; ext z
      exact ⟨by rintro ⟨l, rfl⟩; exact (t.equivFin.symm l).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩⟩
  have hgB : ∀ l, g l ∈ B := fun l => hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  have hBO := le_localizationAt B P hP
  have hinvF : ∀ θ ∈ extendedFoliation K F, ∀ η ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ extendedFoliation K F := fun θ h η h' => lie_mem_extendedFoliation hF h h'
  obtain ⟨t, Y, b, X', hY, hb, hYb, hX', hX'b, ha', hspan, hind⟩ := exists_adapted_basis (TT := logFoliationOn K F (localizationAt B P) x')
    {z | ∃ l, (z : E) = g l} (fun Z hZ z => by
      obtain ⟨θ, hθ⟩ := exists_derivation_extend_of_subalgebra_algebraic (localizationAt B P) K (fun y hy => by
        obtain ⟨a, ha, b, hb, h⟩ := hfr y hy
        exact ⟨a, hBO ha, b, hBO hb, h⟩) Z
      obtain ⟨w, hw, e⟩ := derivation_mem_ideal_of_generators hg hP (maximalIdeal _) θ
        (fun l => ⟨_, hZ ⟨g l, hBO (hgB l)⟩ ⟨l, rfl⟩, hθ ⟨g l, hBO (hgB l)⟩⟩) z z.2
      rwa [show Z z = w from Subtype.ext ((hθ z).symm.trans e)]) ⟨hXi, hfc, ha⟩
  have hW : ∀ v, Sum.elim Y X' v ∈ logFoliationOn K F (localizationAt B P) x' := by
    rintro (i | j)
    exacts [hY i, (hX' j).1]
  choose θ hθF hθ using fun v => (Submodule.mem_inf.1 (hW v)).2
  choose lg hlg using fun v i => Ideal.mem_span_singleton'.1 ((Submodule.mem_inf.1 (hW v)).1 i)

  let M : Submodule B (Fin N ⊕ Fin r → B) :=
    { carrier := {y | ∃ η ∈ extendedFoliation K F, (∀ l, η (g l) = y (.inl l)) ∧ ∀ i, η (x i) = y (.inr i) * x i}
      add_mem' := by
        rintro y y' ⟨η, h, h1, h2⟩ ⟨η', h', h1', h2'⟩
        exact ⟨η + η', add_mem h h', fun l => by simp [h1, h1'], fun i => by simp [h2, h2', add_mul]⟩
      zero_mem' := ⟨0, zero_mem _, by simp, by simp⟩
      smul_mem' := by
        rintro β y ⟨η, h, h1, h2⟩
        exact ⟨(β : E) • η, Submodule.smul_mem _ _ h, fun l => by simp [h1], fun i => by simp [h2, mul_assoc]⟩ }
  obtain ⟨ne, ym, hym⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian M)
  choose η hηF hη1 hη2 using fun e => (show ym e ∈ M from hym ▸ Submodule.subset_span ⟨e, rfl⟩)
  have hηO : ∀ e, ∀ z ∈ localizationAt B P, η e z ∈ localizationAt B P := fun e z hz => by
    obtain ⟨w, -, e'⟩ := derivation_mem_ideal_of_generators hg hP ⊤ (η e) (fun l => ⟨⟨_, hBO (ym e (.inl l)).2⟩, trivial, hη1 e l⟩) z hz
    rw [e']; exact w.2
  choose co hco using fun e => hspan (restrictDerivation _ (η e) (hηO e)) (Submodule.mem_inf.2 ⟨fun i =>
    Ideal.mem_span_singleton'.2 ⟨⟨_, hBO (ym e (.inr i)).2⟩, Subtype.ext (by
      show _ * (x' i : E) = η e (x' i); rw [hx' i, hη2])⟩, η e, hηF e, fun _ => rfl⟩)
  have hcoE : ∀ e l, η e (g l) = ∑ v, (co e v : E) * θ v (g l) := fun e l => by
    have := congrArg (fun D : Derivation k (localizationAt B P) (localizationAt B P) => ((D ⟨g l, hBO (hgB l)⟩ : localizationAt B P) : E)) (hco e)
    simp only [coe_sum_smul_derivation_apply, ← hθ] at this
    exact this

  choose fa fd hfd hfe using fun i => (mem_localizationAt_iff B P hP _).1 (f i).2
  have hfd0 := fun i => coe_ne_zero_of_not_mem_prime B P hP (hfd i)
  have hR := hReg k E B hfg P hP c fa (fun i => ⟨fa i, hBO (fa i).2⟩) (fun _ => rfl) (by
    have e : ∀ i, (⟨fa i, hBO (fa i).2⟩ : localizationAt B P) = ⟨fd i, hBO (fd i).2⟩ * f i := fun i => Subtype.ext (by
      show (fa i : E) = fd i * f i; rw [hfe, mul_div_cancel₀ _ (hfd0 i)])
    rw [isPartOfRegularSystem_iff]
    refine ⟨fun i => e i ▸ Ideal.mul_mem_left _ _ (hfc.1 i).1, fun β hβ i => ?_⟩
    have := hfc.2.2 (fun i => β i * ⟨fd i, hBO (fd i).2⟩) (by simpa only [e, mul_assoc] using hβ) i
    exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem this).resolve_right fun h => hfd i ((mem_maximalIdeal_locAt_iff hP _).1 h))
  have hfT : ∀ v i, Sum.elim Y X' v (f i) ∈ maximalIdeal (localizationAt B P) := fun v i => (hfc.1 i).2 _ (hW v)
  obtain ⟨f0, hf0, hEv⟩ := HoldsGenericallyOn.and hP hR <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun p : (Fin t ⊕ Fin s) × Fin N => holdsGenericallyOn_mem_locAt hP (Sum.elim Y X' p.1 ⟨g p.2, hBO (hgB p.2)⟩)) <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun p : (Fin t ⊕ Fin s) × Fin r => holdsGenericallyOn_mem_locAt hP (lg p.1 p.2)) <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun p : Fin ne × (Fin t ⊕ Fin s) => holdsGenericallyOn_mem_locAt hP (co p.1 p.2)) <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun p : Fin s × Fin N => holdsGenericallyOn_mem_maximalIdeal hP ((hX' p.1).2 ⟨g p.2, hBO (hgB p.2)⟩)) <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun i => holdsGenericallyOn_mem_maximalIdeal hP (hfc.1 i).1) <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun p : (Fin t ⊕ Fin s) × Fin c => holdsGenericallyOn_mem_maximalIdeal hP (hfT p.1 p.2)) <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun p : Fin s × Fin c => holdsGenericallyOn_mem_maximalIdeal_sq hP (ha' p.1 p.2)) <| HoldsGenericallyOn.and hP
    (HoldsGenericallyOn.all hP fun p : Fin s × Fin c × Fin c => holdsGenericallyOn_mem_locAt hP (a p.1 p.2.1 p.2.2))
    (HoldsGenericallyOn.and hP (holdsGenericallyOn_nN hP a hNN) (HoldsGenericallyOn.all hP (Φ := fun i Q => fd i ∉ Q) fun i => ⟨fd i, hfd i, fun _ _ _ h => h⟩))
  refine ⟨f0, hf0, fun Q hQ hPQ hn x'' hx'' => ?_⟩
  obtain ⟨⟨_, fb, hfb, hfbd⟩, e1, e2, e3, e4, e5, e6, e7, e8, e9, e11⟩ := hEv Q hQ hPQ hn
  have hBQ := le_localizationAt B Q hQ
  have hQP : localizationAt B Q ≤ localizationAt B P := localizationAt_mono _ fun z hz h => hz (hPQ h)
  choose bl hbl using hb
  have hθg : ∀ v l, θ v (g l) = (Sum.elim Y X' v ⟨g l, hBO (hgB l)⟩ : localizationAt B P) := fun v l => hθ v ⟨g l, hBO (hgB l)⟩
  refine isFreeStronglyGoodAt_locAt_of_adapted_derivations hinvF hg hQ x'' θ hθF (fun v l => hθg v l ▸ e1 (v, l))
    (fun v i => ⟨_, e2 (v, i), by rw [hx'' i, ← hx' i, hθ, ← hlg, Subalgebra.coe_mul]⟩) (fun ζ hζF h1 h2 => ?_)
    (fun e he v => ?_) bl (fun i l => ?_) (fun j l => ?_) (fun j l => hθg (.inr j) l ▸ e4 (j, l))
    (fun i => ⟨f i, (e5 i).1⟩) (fun i => pow_one (maximalIdeal (localizationAt B Q)) ▸ (e5 i).2)
    (fun v i => (hθ v (f i)).symm ▸ e6 (v, i)) (fun β hβ i => ?_) (fun j i l => ⟨a j i l, e8 (j, i, l)⟩)
    (fun j i => ?_) (e9 hQ _ fun _ _ _ => rfl)
  · choose lz hlz hlz' using h2
    obtain ⟨d, hd, y, hy⟩ := exists_common_denominator_locAt hQ
      (Sum.elim (fun l => ⟨_, h1 l⟩) fun i => ⟨_, hlz i⟩ : Fin N ⊕ Fin r → localizationAt B Q)
    have hd0 := coe_ne_zero_of_not_mem_prime B Q hQ hd
    have hyM : y ∈ Submodule.span B (Set.range ym) := by
      rw [hym]
      exact ⟨(d : E) • ζ, Submodule.smul_mem _ _ hζF, fun l => (hy (.inl l)).symm, fun i => by
        rw [hy, Derivation.smul_apply, smul_eq_mul, mul_assoc, ← hx'' i, hlz']; rfl⟩
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hyM
    have hdi : (d : E)⁻¹ ∈ localizationAt B Q := (mem_localizationAt_iff B Q hQ _).2 ⟨1, _, hd, by simp⟩
    refine ⟨fun v => ⟨(d : E)⁻¹ * ∑ e, (β e : E) * co e v, mul_mem hdi
      (Subalgebra.sum_mem _ fun e _ => mul_mem (hBQ (β e).2) (e3 (e, v)))⟩, fun l => ?_⟩
    have h3 : ∑ e, (β e : E) * ym e (.inl l) = d * ζ (g l) := by
      rw [← show (y (.inl l) : E) = d * ζ (g l) from hy (.inl l), ← hβ, Finset.sum_apply]
      push_cast; rfl
    simp only [← hη1, hcoE] at h3
    rw [← inv_mul_cancel_left₀ hd0 (ζ (g l)), ← h3]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · have h1 : ∑ v, (⟨e v, hQP (e v).2⟩ : localizationAt B P) • Sum.elim Y X' v = 0 := Derivation.ext fun z => Subtype.ext (by
      obtain ⟨w, hw, e'⟩ := derivation_mem_ideal_of_generators hg hP ⊥ (∑ v, (e v : E) • θ v) (fun l => ⟨0, rfl, by
        rw [derivation_finset_sum_apply'']; exact he l⟩) z z.2
      rw [derivation_finset_sum_apply'', show w = 0 from hw] at e'
      rw [coe_sum_smul_derivation_apply]; simp only [← hθ]; exact e')
    exact congrArg (fun z : localizationAt B P => (z : E)) (Fintype.linearIndependent_iff.1 hind _ h1 v)
  · rw [← hbl, hθ, Sum.elim_inl, hYb]; split_ifs <;> rfl
  · rw [← hbl, hθ, Sum.elim_inr, hX'b]; rfl
  · let di : Fin c → localizationAt B Q := fun i => ⟨(fd i : E)⁻¹, (mem_localizationAt_iff B Q hQ _).2 ⟨1, _, e11 i, by simp⟩⟩
    have e : ∀ i, (⟨f i, (e5 i).1⟩ : localizationAt B Q) = di i * fb i := fun i => Subtype.ext (by
      show (f i : E) = (fd i : E)⁻¹ * fb i; rw [hfe, hfb i, div_eq_inv_mul])
    have := ((isPartOfRegularSystem_iff fb).1 hfbd).2 (fun i => β i * di i) (by simpa only [e, mul_assoc] using hβ) i
    exact ((maximalIdeal.isMaximal _).isPrime.mem_or_mem this).resolve_right fun h =>
      h (isUnit_of_inv_mem _ (inv_ne_zero (hfd0 i)) (by rw [inv_inv]; exact hBQ (fd i).2))
  · have e : θ (.inr j) (f i) - ∑ l, (a j i l : E) * f l = ((X' j (f i) - ∑ l, a j i l * f l : localizationAt B P) : E) := by
      rw [hθ]; push_cast; rfl
    exact e ▸ e7 (j, i)

end Foliation.AllRanks.Local.Uniformization
