import Mathlib

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p]

def spanFrobeniusImage (B : Submodule E Rg) : Submodule E Rg := span E ((fun x => x ^ p) '' (B : Set Rg))

theorem pow_mem_span_image_pow {S : Set Rg} {x : Rg} (hx : x ∈ span E S) :
    x ^ p ∈ span E ((fun y => y ^ p) '' S) := by
  induction hx using Submodule.span_induction with
  | mem x h => exact subset_span ⟨x, h, rfl⟩
  | zero => rw [zero_pow (Fact.out : p.Prime).ne_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_pow_char]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_pow]; exact smul_mem _ _ hx

theorem spanFrobeniusImage_span (S : Set Rg) : spanFrobeniusImage p (span E S) = span E ((fun y => y ^ p) '' S) := by
  apply le_antisymm
  · rw [spanFrobeniusImage, span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact pow_mem_span_image_pow p hx
  · apply span_mono
    exact Set.image_mono subset_span

theorem spanFrobeniusImage_le_iff {B C : Submodule E Rg} : spanFrobeniusImage p B ≤ C ↔ ∀ x ∈ B, x ^ p ∈ C := by
  rw [spanFrobeniusImage, span_le]
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

theorem spanFrobeniusImage_mono {B C : Submodule E Rg} (h : B ≤ C) : spanFrobeniusImage p B ≤ spanFrobeniusImage p C :=
  span_mono (Set.image_mono h)

theorem spanFrobeniusImage_sup_le (B C : Submodule E Rg) : spanFrobeniusImage p (B ⊔ C) ≤ spanFrobeniusImage p B ⊔ spanFrobeniusImage p C := by
  rw [spanFrobeniusImage_le_iff]
  intro x hx
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_sup.1 hx
  rw [add_pow_char]
  exact add_mem (mem_sup_left (subset_span ⟨b, hb, rfl⟩)) (mem_sup_right (subset_span ⟨c, hc, rfl⟩))

theorem finiteDimensional_spanFrobeniusImage (B : Submodule E Rg) [FiniteDimensional E B] : FiniteDimensional E (spanFrobeniusImage p B) := by
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  rw [← hS, spanFrobeniusImage_span]
  exact FiniteDimensional.span_of_finite E ((S.finite_toSet).image _)

def LinearIndependentMod {ι : Type*} [Fintype ι] (W : Submodule E Rg) (x : ι → Rg) : Prop :=
  ∀ c : ι → E, ∑ i, c i • x i ∈ W → ∀ i, c i = 0

theorem finrank_sup_span_range_of_linearIndependentMod {ι : Type*} [Fintype ι] (W : Submodule E Rg) [FiniteDimensional E W]
    (x : ι → Rg) (hx : LinearIndependentMod W x) :
    finrank E (W ⊔ span E (Set.range x) : Submodule E Rg) = finrank E W + Fintype.card ι := by
  have hli : LinearIndependent E x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact hx c (by rw [hc]; exact zero_mem _)
  have hinf : W ⊓ span E (Set.range x) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hyW, hyx⟩ := mem_inf.1 hy
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun E).1 hyx
    have := hx c hyW
    simp [this]
  have : FiniteDimensional E (span E (Set.range x)) :=
    FiniteDimensional.span_of_finite E (Set.finite_range x)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (span E (Set.range x))
  rw [hinf, finrank_bot, add_zero, finrank_span_eq_card hli] at h1
  exact h1

theorem finrank_sup_le_finrank_add_finrank (X Y : Submodule E Rg) [FiniteDimensional E X] [FiniteDimensional E Y] :
    finrank E (X ⊔ Y : Submodule E Rg) ≤ finrank E X + finrank E Y := by
  have := Submodule.finrank_sup_add_finrank_inf_eq X Y
  omega

theorem finrank_span_singleton_le_one (w : Rg) : finrank E (span E {w} : Submodule E Rg) ≤ 1 := by
  have h := finrank_span_finset_le_card (R := E) ({w} : Finset Rg)
  rw [Finset.coe_singleton, Finset.card_singleton] at h
  exact h

theorem finrank_sup_spanFrobeniusImage_add_finrank_le (W' V' : Submodule E Rg) [FiniteDimensional E V'] [FiniteDimensional E W'] :
    ∀ B : Submodule E Rg, B ≤ V' → finrank E (W' ⊔ spanFrobeniusImage p V' : Submodule E Rg) + finrank E B ≤
      finrank E (W' ⊔ spanFrobeniusImage p B : Submodule E Rg) + finrank E V' := by
  suffices H : ∀ k, ∀ B : Submodule E Rg, B ≤ V' → finrank E V' - finrank E B = k →
      finrank E (W' ⊔ spanFrobeniusImage p V' : Submodule E Rg) + finrank E B ≤
      finrank E (W' ⊔ spanFrobeniusImage p B : Submodule E Rg) + finrank E V' from
    fun B hB => H _ B hB rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro B hB hk
  have : FiniteDimensional E B := Submodule.finiteDimensional_of_le hB
  by_cases hBV : B = V'
  · subst hBV
    exact le_refl _
  obtain ⟨v, hvV, hvB⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hB hBV)
  have hv0 : v ≠ 0 := fun h => hvB (h ▸ zero_mem _)
  have hB'V : B ⊔ span E {v} ≤ V' := sup_le hB (span_le.2 (Set.singleton_subset_iff.2 hvV))
  have : FiniteDimensional E (B ⊔ span E {v} : Submodule E Rg) :=
    Submodule.finiteDimensional_of_le hB'V
  have hfB' : finrank E (B ⊔ span E {v} : Submodule E Rg) = finrank E B + 1 := by
    have hinf : B ⊓ span E {v} = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨hwB, hwv⟩ := mem_inf.1 hw
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 hwv
      by_cases ha : a = 0
      · simp [ha]
      · exact absurd ((smul_mem_iff B ha).1 hwB) hvB
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq B (span E {v})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at h1
    exact h1
  have := finiteDimensional_spanFrobeniusImage p B
  have := finiteDimensional_spanFrobeniusImage p (B ⊔ span E {v})
  have := finiteDimensional_spanFrobeniusImage p V'
  have hF : finrank E (W' ⊔ spanFrobeniusImage p (B ⊔ span E {v}) : Submodule E Rg) ≤
      finrank E (W' ⊔ spanFrobeniusImage p B : Submodule E Rg) + 1 := by
    have hle : W' ⊔ spanFrobeniusImage p (B ⊔ span E {v}) ≤ (W' ⊔ spanFrobeniusImage p B) ⊔ span E {v ^ p} := by
      refine sup_le (le_sup_left.trans le_sup_left) ((spanFrobeniusImage_sup_le p B _).trans (sup_le
        (le_sup_right.trans le_sup_left) ?_))
      rw [spanFrobeniusImage_span, Set.image_singleton]
      exact le_sup_right
    calc finrank E (W' ⊔ spanFrobeniusImage p (B ⊔ span E {v}) : Submodule E Rg)
        ≤ finrank E ((W' ⊔ spanFrobeniusImage p B) ⊔ span E {v ^ p} : Submodule E Rg) :=
          Submodule.finrank_mono hle
      _ ≤ finrank E (W' ⊔ spanFrobeniusImage p B : Submodule E Rg) +
          finrank E (span E {v ^ p} : Submodule E Rg) := finrank_sup_le_finrank_add_finrank _ _
      _ ≤ _ := by
          have := finrank_span_singleton_le_one (E := E) (v ^ p)
          omega
  have hmono := Submodule.finrank_mono hB'V
  have hk' : finrank E V' - finrank E (B ⊔ span E {v} : Submodule E Rg) < k := by omega
  have := ih _ hk' _ hB'V rfl
  omega

theorem linearIndependentMod_pow_of_finrank_le (W V' W' V'' : Submodule E Rg) [FiniteDimensional E V'] [FiniteDimensional E W']
    [FiniteDimensional E V''] (hWV : W ≤ V') (hW'V : W' ≤ V'') (hFW : spanFrobeniusImage p W ≤ W')
    (hV : V'' ≤ W' ⊔ spanFrobeniusImage p V')
    (hdim : finrank E V' + finrank E W' ≤ finrank E V'' + finrank E W)
    {ι : Type*} [Fintype ι] (x : ι → Rg) (hxV : ∀ i, x i ∈ V') (hx : LinearIndependentMod W x) :
    LinearIndependentMod W' (fun i => x i ^ p) := by
  classical
  have : FiniteDimensional E W := Submodule.finiteDimensional_of_le hWV
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  have hBV : W ⊔ span E (Set.range x) ≤ V' :=
    sup_le hWV (span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxV i))
  have hfB := finrank_sup_span_range_of_linearIndependentMod W x hx
  have hL1 := finrank_sup_spanFrobeniusImage_add_finrank_le p W' V' _ hBV
  have := finiteDimensional_spanFrobeniusImage p V'
  have : FiniteDimensional E (span E (Set.range fun i => x i ^ p)) :=
    FiniteDimensional.span_of_finite E (Set.finite_range _)
  have hsB : W' ⊔ spanFrobeniusImage p (W ⊔ span E (Set.range x)) ≤
      W' ⊔ span E (Set.range fun i => x i ^ p) := by
    refine sup_le le_sup_left ((spanFrobeniusImage_sup_le p _ _).trans (sup_le (hFW.trans le_sup_left) ?_))
    rw [spanFrobeniusImage_span, ← Set.range_comp]
    exact le_sup_right
  set s := (Finset.univ.erase i0).image (fun i => x i ^ p) with hs
  have hmem : x i0 ^ p ∈ W' ⊔ span E (s : Set Rg) := by
    have hsum := Finset.add_sum_erase Finset.univ (fun i => c i • x i ^ p) (Finset.mem_univ i0)
    have h2 : c i0 • x i0 ^ p =
        ∑ i, c i • x i ^ p - ∑ i ∈ Finset.univ.erase i0, c i • x i ^ p := by
      rw [← hsum]; abel
    have h3 : x i0 ^ p = (c i0)⁻¹ • (c i0 • x i0 ^ p) := by
      rw [smul_smul, inv_mul_cancel₀ hi0, one_smul]
    rw [h3, h2]
    refine smul_mem _ _ (sub_mem (mem_sup_left hc)
      (mem_sup_right (sum_mem fun i hi => smul_mem _ _ ?_)))
    exact subset_span (by
      rw [hs, Finset.coe_image]
      exact Set.mem_image_of_mem _ (Finset.mem_coe.2 hi))
  have hle2 : W' ⊔ span E (Set.range fun i => x i ^ p) ≤ W' ⊔ span E (s : Set Rg) := by
    refine sup_le le_sup_left (span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i0
    · subst hi
      exact hmem
    · have hi' : i ∈ Finset.univ.erase i0 := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
      have hxs : x i ^ p ∈ (s : Set Rg) := by
        rw [hs, Finset.coe_image]
        exact Set.mem_image_of_mem _ (Finset.mem_coe.2 hi')
      exact mem_sup_right (subset_span hxs)
  have : FiniteDimensional E (span E (s : Set Rg)) :=
    FiniteDimensional.span_of_finite E s.finite_toSet
  have hcard : s.card ≤ Fintype.card ι - 1 := by
    rw [hs]
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hspan : finrank E (span E (s : Set Rg)) ≤ s.card := finrank_span_finset_le_card (R := E) s
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i0⟩
  have : FiniteDimensional E (W ⊔ span E (Set.range x) : Submodule E Rg) :=
    Submodule.finiteDimensional_of_le hBV
  have := finiteDimensional_spanFrobeniusImage p (W ⊔ span E (Set.range x))
  have e1 := Submodule.finrank_mono (hsB.trans hle2)
  have e2 := finrank_sup_le_finrank_add_finrank W' (span E (s : Set Rg))
  have e3 := Submodule.finrank_mono hV
  omega

end

section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p] {N : ℕ} (z : Fin N → Rg)

def powSpanFiltration (e : ℕ) : Submodule E Rg := span E (Set.range fun x : Fin N × Fin e => z x.1 ^ p ^ (x.2 : ℕ))

instance instFiniteDimensionalPowSpanFiltration (e : ℕ) : FiniteDimensional E (powSpanFiltration (E := E) p z e) :=
  FiniteDimensional.span_of_finite E (Set.finite_range _)

theorem pow_pow_mem_powSpanFiltration {e n : ℕ} (h : n < e) (i : Fin N) : z i ^ p ^ n ∈ powSpanFiltration (E := E) p z e :=
  subset_span ⟨(i, ⟨n, h⟩), rfl⟩

theorem powSpanFiltration_mono {e e' : ℕ} (h : e ≤ e') : powSpanFiltration (E := E) p z e ≤ powSpanFiltration p z e' := by
  rw [powSpanFiltration, span_le]
  rintro _ ⟨⟨i, n⟩, rfl⟩
  exact pow_pow_mem_powSpanFiltration p z (lt_of_lt_of_le n.2 h) i

theorem powSpanFiltration_zero : powSpanFiltration (E := E) p z 0 = ⊥ := by
  rw [powSpanFiltration, Set.range_eq_empty, span_empty]

theorem spanFrobeniusImage_powSpanFiltration_le (e : ℕ) : spanFrobeniusImage p (powSpanFiltration (E := E) p z e) ≤ powSpanFiltration p z (e + 1) := by
  rw [powSpanFiltration, spanFrobeniusImage_span, span_le]
  rintro _ ⟨_, ⟨⟨i, n⟩, rfl⟩, rfl⟩
  show (z i ^ p ^ (n : ℕ)) ^ p ∈ _
  rw [← pow_mul, ← pow_succ]
  exact pow_pow_mem_powSpanFiltration p z (by omega) i

theorem powSpanFiltration_add_two_le (e : ℕ) :
    powSpanFiltration (E := E) p z (e + 2) ≤ powSpanFiltration p z (e + 1) ⊔ spanFrobeniusImage p (powSpanFiltration p z (e + 1)) := by
  rw [powSpanFiltration, span_le]
  rintro _ ⟨⟨i, n⟩, rfl⟩
  by_cases h : (n : ℕ) < e + 1
  · exact mem_sup_left (pow_pow_mem_powSpanFiltration p z h i)
  · have hn : (n : ℕ) = e + 1 := by omega
    apply mem_sup_right
    show z i ^ p ^ (n : ℕ) ∈ _
    rw [hn]
    refine subset_span ⟨z i ^ p ^ e, pow_pow_mem_powSpanFiltration p z (Nat.lt_succ_self e) i, ?_⟩
    show (z i ^ p ^ e) ^ p = _
    rw [← pow_mul, ← pow_succ]

noncomputable def gradedFinrank (e : ℕ) : ℕ := finrank E (powSpanFiltration (E := E) p z (e + 1)) - finrank E (powSpanFiltration (E := E) p z e)

theorem gradedFinrank_succ_le (e : ℕ) : gradedFinrank (E := E) p z (e + 1) ≤ gradedFinrank (E := E) p z e := by
  have h := finrank_sup_spanFrobeniusImage_add_finrank_le p (powSpanFiltration (E := E) p z (e + 1)) (powSpanFiltration p z (e + 1)) (powSpanFiltration p z e)
    (powSpanFiltration_mono p z ((by omega : e ≤ e + 1)))
  have h1 : powSpanFiltration (E := E) p z (e + 1) ⊔ spanFrobeniusImage p (powSpanFiltration p z e) = powSpanFiltration p z (e + 1) :=
    sup_eq_left.2 (spanFrobeniusImage_powSpanFiltration_le p z e)
  rw [h1] at h
  have := finiteDimensional_spanFrobeniusImage p (powSpanFiltration (E := E) p z (e + 1))
  have h2 := Submodule.finrank_mono (powSpanFiltration_add_two_le (E := E) p z e)
  have h3 := Submodule.finrank_mono (powSpanFiltration_mono (E := E) p z ((by omega : e ≤ e + 1)))
  have h4 := Submodule.finrank_mono (powSpanFiltration_mono (E := E) p z ((by omega : e + 1 ≤ e + 2)))
  unfold gradedFinrank
  rw [show e + 1 + 1 = e + 2 from rfl]
  omega

theorem exists_forall_ge_gradedFinrank_eq : ∃ n, ∀ e, n ≤ e → gradedFinrank (E := E) p z e = gradedFinrank (E := E) p z n := by
  have hne : (Set.range (gradedFinrank (E := E) p z)).Nonempty := Set.range_nonempty _
  obtain ⟨n, hn⟩ := Nat.sInf_mem hne
  refine ⟨n, fun e he => le_antisymm ?_ ?_⟩
  · exact antitone_nat_of_succ_le (gradedFinrank_succ_le (E := E) p z) he
  · rw [hn]
    exact Nat.sInf_le ⟨e, rfl⟩

theorem linearIndependentMod_pow_of_gradedFinrank_stable {n : ℕ} (hn : ∀ e, n ≤ e → gradedFinrank (E := E) p z e = gradedFinrank (E := E) p z n) {e : ℕ}
    (he : n ≤ e) {ι : Type*} [Fintype ι] (x : ι → Rg) (hxV : ∀ i, x i ∈ powSpanFiltration (E := E) p z (e + 1))
    (hx : LinearIndependentMod (powSpanFiltration (E := E) p z e) x) :
    LinearIndependentMod (powSpanFiltration (E := E) p z (e + 1)) (fun i => x i ^ p) := by
  have h1 := hn e he
  have h2 := hn (e + 1) (by omega)
  have h3 := Submodule.finrank_mono (powSpanFiltration_mono (E := E) p z ((by omega : e ≤ e + 1)))
  have h4 := Submodule.finrank_mono (powSpanFiltration_mono (E := E) p z ((by omega : e + 1 ≤ e + 2)))
  refine linearIndependentMod_pow_of_finrank_le p (powSpanFiltration p z e) (powSpanFiltration p z (e + 1)) (powSpanFiltration p z (e + 1)) (powSpanFiltration p z (e + 2))
    (powSpanFiltration_mono p z ((by omega : e ≤ e + 1))) (powSpanFiltration_mono p z ((by omega : e + 1 ≤ e + 2)))
    (spanFrobeniusImage_powSpanFiltration_le p z e) (powSpanFiltration_add_two_le p z e) ?_ x hxV hx
  unfold gradedFinrank at h1 h2
  rw [show e + 1 + 1 = e + 2 from rfl] at h2
  omega

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration
