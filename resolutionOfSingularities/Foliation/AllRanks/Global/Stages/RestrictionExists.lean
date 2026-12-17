import Foliation.AllRanks.Global.Stages.DatumActionBaseChange
import Foliation.AllRanks.Global.Stages.DerivationQuotientDescent

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

theorem fourfold_sum_substitute {M : Type*} [CommRing M] {n m : ℕ} (η ζ : Fin n → M) (α β : Fin m → M)
    (u w : Fin m → Fin n → M) (C : Fin n → Fin n → M)
    (hη : ∀ i, η i = ∑ a, α a * u a i) (hζ : ∀ j, ζ j = ∑ b, β b * w b j) :
    ∑ i, ∑ j, η i * ζ j * C i j = ∑ a, ∑ b, α a * β b * ∑ i, ∑ j, u a i * w b j * C i j := by
  have key : ∀ i j, η i * ζ j * C i j = ∑ a, ∑ b, α a * β b * (u a i * w b j * C i j) := by
    intro i j
    rw [hη, hζ, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [key, Finset.mul_sum]
  calc ∑ i, ∑ j, ∑ a, ∑ b, α a * β b * (u a i * w b j * C i j)
      = ∑ i, ∑ a, ∑ j, ∑ b, α a * β b * (u a i * w b j * C i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, α a * β b * (u a i * w b j * C i j) := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, α a * β b * (u a i * w b j * C i j) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, α a * β b * (u a i * w b j * C i j) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem exists_restriction_datum {M : Type*} [CommRing M] (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (x : M) (hx : x ∈ Δ.ideal)
    (r0 : ℕ) (hr : Δ.rank = r0 + 1) (i0 : Fin Δ.rank) (u0 : M) (hu : u0 * Δ.derivation i0 x = 1) :
    ∃ (Δ' : DerivationDatum (M ⧸ Ideal.span {x})) (hr' : Δ'.rank = r0)
      (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M ⧸ Ideal.span {x})),
      Δ'.IsLieDatum ∧ IsRestrictionDatum Δ x (Pi.single i0 u0) Δ' (Ideal.Quotient.mk (Ideal.span {x})) ρ ∧
      ∀ (j : Fin r0) (f : M), Δ'.derivation (Fin.cast hr'.symm j) (Ideal.Quotient.mk (Ideal.span {x}) f) =
        Ideal.Quotient.mk (Ideal.span {x})
          (Δ.derivation (Fin.cast hr.symm ((Fin.cast hr i0).succAbove j)) f -
            Δ.derivation (Fin.cast hr.symm ((Fin.cast hr i0).succAbove j)) x * u0 * Δ.derivation i0 f) := by
  classical
  obtain ⟨r, D, c, R⟩ := Δ
  dsimp only at hr i0 hu hx ⊢
  subst hr
  simp only [Fin.cast_eq_self]
  set Δ : DerivationDatum M := ⟨r0 + 1, D, c, R⟩ with hΔ
  have hDD : Δ.derivation = D := rfl
  have hcc : Δ.structConst = c := rfl
  set I := Ideal.span {x} with hI
  set mk := Ideal.Quotient.mk I with hmk
  set Yv : Fin (r0 + 1) → M := Pi.single i0 u0 with hYv
  have hYf : ∀ f, Δ.action Yv f = u0 * D i0 f := by
    intro f; simp [DerivationDatum.action, hYv, Pi.single_apply, hDD]
  have hYx : Δ.action Yv x = 1 := by rw [hYf, hu]
  set emb : Fin r0 → Fin (r0 + 1) := fun j => i0.succAbove j with hemb
  set ε : Fin (r0 + 1) → Fin (r0 + 1) → M := fun i => Pi.single i 1 - Δ.derivation i x • Yv with hε
  have hεG : ∀ i, ε i ∈ Δ.fieldsVanishingOn [x] := by
    intro i
    rw [DerivationDatum.mem_G_singleton_iff, hε]; dsimp only
    rw [DerivationDatum.sub_act, DerivationDatum.act_single_one, DerivationDatum.smul_act, hYx, mul_one, sub_self]
  have hε0 : ε i0 = 0 := by
    funext k
    by_cases hk : k = i0
    · subst hk; simp [hε, hYv, hDD, mul_comm, hu]
    · simp [hε, hYv, Pi.single_apply, hk]
  have hεemb : ∀ j k, ε (emb j) (emb k) = if j = k then 1 else 0 := by
    intro j k
    have hne : emb k ≠ i0 := Fin.succAbove_ne i0 k
    simp [hε, hYv, Pi.single_apply, hne, hemb, Fin.succAbove_right_inj, eq_comm]
  have hdec : ∀ η ∈ Δ.fieldsVanishingOn [x], η = ∑ j, η (emb j) • ε (emb j) := by
    intro η hη
    have h := DerivationDatum.eq_sum_smul_of_act_eq_zero Δ x Yv η ((DerivationDatum.mem_G_singleton_iff Δ x η).1 hη)
    rw [Fin.sum_univ_succAbove _ i0] at h
    have h0 : η i0 • (Pi.single i0 1 - Δ.derivation i0 x • Yv) = 0 := by
      have : (Pi.single i0 1 - Δ.derivation i0 x • Yv) = ε i0 := rfl
      rw [this, hε0, smul_zero]
    rw [h0, zero_add] at h
    exact h
  have hdecA : ∀ η ∈ Δ.fieldsVanishingOn [x], ∀ i, η i = ∑ a, η (emb a) * ε (emb a) i := by
    intro η hη i
    conv_lhs => rw [hdec η hη]
    simp [Finset.sum_apply]
  have hεact : ∀ j f, Δ.action (ε (emb j)) f = D (emb j) f - D (emb j) x * u0 * D i0 f := by
    intro j f
    rw [hε]; dsimp only
    rw [DerivationDatum.sub_act, DerivationDatum.act_single_one, DerivationDatum.smul_act, hYf]
    change D (emb j) f - D (emb j) x * (u0 * D i0 f) = _
    ring
  set E : Fin r0 → IntDerivation M := fun j => D (emb j) - (D (emb j) x * u0) • D i0 with hEdef
  have hE : ∀ j f, E j f = D (emb j) f - D (emb j) x * u0 * D i0 f := by
    intro j f
    show (D (emb j) - (D (emb j) x * u0) • D i0) f = _
    rw [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, mul_assoc]
  have hEx : ∀ j, E j x = 0 := by
    intro j; rw [hE, mul_assoc, hu, mul_one, sub_self]
  set D' : Fin r0 → IntDerivation (M ⧸ I) := fun j => quotientDerivationOfMapsTo I (E j) (derivation_mem_span_singleton_of_eq_zero (E j) x (hEx j)) with hD'
  have hD'mk : ∀ j f, D' j (mk f) = mk (E j f) := fun j f =>
    quotientDerivationOfMapsTo_mk I (E j) (derivation_mem_span_singleton_of_eq_zero (E j) x (hEx j)) f
  set c' : Fin r0 → Fin r0 → Fin r0 → M ⧸ I :=
    fun i j l => mk (Δ.bracket (ε (emb i)) (ε (emb j)) (emb l)) with hc'
  set Δ' : DerivationDatum (M ⧸ I) := ⟨r0, D', c', R.map mk⟩ with hΔ'
  set ρ : (Fin (r0 + 1) → M) → (Fin r0 → M ⧸ I) := fun ξ j => mk (ξ (emb j)) with hρ

  have hact' : ∀ η ∈ Δ.fieldsVanishingOn [x], ∀ f, Δ'.action (ρ η) (mk f) = mk (Δ.action η f) := by
    intro η hη f
    conv_rhs => rw [hdec η hη]
    rw [DerivationDatum.sum_act, map_sum]
    show ∑ j, ρ η j * D' j (mk f) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [DerivationDatum.smul_act, map_mul, hD'mk, hE, hεact]

  have hc'eq : ∀ a b l, c' a b l = mk (∑ i, ∑ j, ε (emb a) i * ε (emb b) j * c i j (emb l)) := by
    intro a b l
    have hconst : ∀ (η : Fin (r0 + 1) → M) (t : M), (t = 0 ∨ t = 1) → Δ.action η t = 0 := by
      intro η t ht
      rcases ht with rfl | rfl <;> simp [DerivationDatum.action]
    have h1 := hconst (ε (emb a)) (ε (emb b) (emb l)) (by rw [hεemb]; split_ifs <;> simp)
    have h2 := hconst (ε (emb b)) (ε (emb a) (emb l)) (by rw [hεemb]; split_ifs <;> simp)
    show mk (Δ.bracket (ε (emb a)) (ε (emb b)) (emb l)) = _
    simp only [DerivationDatum.bracket, h1, h2, add_zero, sub_zero, hcc]
    rfl

  have hbrk : ∀ η ∈ Δ.fieldsVanishingOn [x], ∀ ζ ∈ Δ.fieldsVanishingOn [x], ρ (Δ.bracket η ζ) = Δ'.bracket (ρ η) (ρ ζ) := by
    intro η hη ζ hζ
    funext l
    show mk ((∑ i, ∑ j, η i * ζ j * c i j (emb l)) + Δ.action η (ζ (emb l)) - Δ.action ζ (η (emb l))) =
      (∑ a, ∑ b, ρ η a * ρ ζ b * c' a b l) + Δ'.action (ρ η) (mk (ζ (emb l))) -
        Δ'.action (ρ ζ) (mk (η (emb l)))
    rw [hact' η hη, hact' ζ hζ, map_sub, map_add,
      fourfold_sum_substitute η ζ (fun a => η (emb a)) (fun b => ζ (emb b)) (fun a => ε (emb a)) (fun b => ε (emb b))
        (fun i j => c i j (emb l)) (hdecA η hη) (hdecA ζ hζ)]
    simp only [map_sum, map_mul, hc'eq]
    rfl

  have honto : ∀ η' : Fin Δ'.rank → M ⧸ I, ∃ η ∈ Δ.fieldsVanishingOn [x], ρ η = η' := by
    intro η'
    choose a ha using fun j => Ideal.Quotient.mk_surjective (η' j)
    refine ⟨∑ j, a j • ε (emb j), DerivationDatum.sum_smul_mem_G_singleton Δ x _ _ _ fun j _ => hεG _, ?_⟩
    funext k
    show mk ((∑ j, a j • ε (emb j)) (emb k)) = η' k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hεemb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact ha k
  have hres : IsRestrictionDatum Δ x Yv Δ' mk ρ := by
    refine ⟨hx, hYx, Ideal.Quotient.mk_surjective, Ideal.mk_ker, honto, ?_, ?_, hact', hbrk, rfl⟩
    · intro η _ ζ _ f
      funext j
      simp [hρ]
    · intro η hη
      constructor
      · intro h0
        have hmem : ∀ j, η (emb j) ∈ I := fun j => by
          rw [← Ideal.Quotient.eq_zero_iff_mem]; exact congrFun h0 j
        choose a ha using fun j => Ideal.mem_span_singleton'.mp (hmem j)
        refine ⟨∑ j, a j • ε (emb j), DerivationDatum.sum_smul_mem_G_singleton Δ x _ _ _ fun j _ => hεG _, ?_⟩
        conv_lhs => rw [hdec η hη]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ha j, smul_smul, mul_comm]
      · rintro ⟨ζ, -, rfl⟩
        funext j
        show mk (x * ζ (emb j)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x)
  have hDat : Δ'.IsLieDatum := by
    refine ⟨?_, ?_, ?_⟩
    · have := hD.1; infer_instance
    · intro n hn
      simpa using (hD.2.1 n hn).map mk
    · intro a b f
      obtain ⟨α, hα, rfl⟩ := honto a
      obtain ⟨β, hβ, rfl⟩ := honto b
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
      rw [← hbrk α hα β hβ, hact' _ (DerivationDatum.brk_mem_G_singleton Δ hD x α β hα hβ), hact' β hβ, hact' α hα,
        hact' α hα, hact' β hβ, hD.2.2, map_sub]
  refine ⟨Δ', rfl, ρ, hDat, hres, ?_⟩
  intro j f
  simp only [Fin.cast_eq_self]
  exact (hD'mk j f).trans (congrArg mk (hE j f))

end Foliation.AllRanks.Global.Stages
