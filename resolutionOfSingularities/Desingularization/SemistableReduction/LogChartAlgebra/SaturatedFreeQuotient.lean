import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates

variable {r : ℕ}

def differenceSubgroup (F : Set (Fin r → ℤ)) (hF0 : (0 : Fin r → ℤ) ∈ F) (hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) :
    AddSubgroup (Fin r → ℤ) where
  carrier := {x | ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂}
  zero_mem' := ⟨0, hF0, 0, hF0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, hadd _ ha _ hc, b + d, hadd _ hb _ hd, by abel⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, by abel⟩

theorem nsmul_mem_of_zero_mem_of_add_mem {F : Set (Fin r → ℤ)} (hF0 : (0 : Fin r → ℤ) ∈ F)
    (hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) {f : Fin r → ℤ} (hf : f ∈ F) (n : ℕ) : n • f ∈ F := by
  induction n with
  | zero => simpa using hF0
  | succ n ih => rw [succ_nsmul]; exact hadd _ ih _ hf

theorem exists_saturated_free_quotient_by_face (Q : AddSubmonoid (Fin r → ℤ)) (hfg : Q.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (F : Set (Fin r → ℤ)) (hFQ : F ⊆ Q)
    (hF0 : (0 : Fin r → ℤ) ∈ F) (hadd : ∀ a ∈ F, ∀ b ∈ F, a + b ∈ F)
    (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) :
    ∃ (r' : ℕ) (φ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r' → Fin r → ℤ),
      Function.Surjective φ ∧ (∀ j, φ (b j) = Pi.single j 1) ∧ (∀ a ∈ Q, φ a = 0 ↔ a ∈ F) ∧
      (∀ a, ∃ f₁ ∈ F, ∃ f₂ ∈ F, a - ∑ j, φ a j • b j = f₁ - f₂) ∧
      (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q.map φ → a ∈ Q.map φ) ∧
      AddSubgroup.closure (Q.map φ : Set (Fin r' → ℤ)) = ⊤ ∧ (Q.map φ).FG := by
  classical
  set G := differenceSubgroup F hF0 hadd with hG
  have hGmem : ∀ x, x ∈ G ↔ ∃ f₁ ∈ F, ∃ f₂ ∈ F, x = f₁ - f₂ := fun x => Iff.rfl
  have htor : ∀ n : ℕ, 0 < n → ∀ x, n • x ∈ G → x ∈ G := by
    intro n hn x hx
    obtain ⟨f₁, h₁, f₂, h₂, hx⟩ := (hGmem _).1 hx
    have hz : n • (x + f₂) = f₁ + (n - 1) • f₂ := by
      rw [smul_add, hx]
      have : n • f₂ = (n - 1) • f₂ + f₂ := by
        rw [← succ_nsmul, Nat.sub_add_cancel hn]
      rw [this]; abel
    have hzF : n • (x + f₂) ∈ F := by rw [hz]; exact hadd _ h₁ _ (nsmul_mem_of_zero_mem_of_add_mem hF0 hadd h₂ _)
    have hzQ : x + f₂ ∈ Q := hsat _ n hn (hFQ hzF)
    have hzF' : x + f₂ ∈ F := by
      refine hface _ hzQ ((n - 1) • (x + f₂)) (AddSubmonoid.nsmul_mem _ hzQ _) ?_
      rw [← succ_nsmul', Nat.sub_add_cancel hn]; exact hzF
    exact (hGmem _).2 ⟨x + f₂, hzF', f₂, h₂, by abel⟩
  let N : Submodule ℤ (Fin r → ℤ) := AddSubgroup.toIntSubmodule G
  have hN : ∀ x, x ∈ N ↔ x ∈ G := fun x => by rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule]; rfl
  haveI : Module.IsTorsionFree ℤ ((Fin r → ℤ) ⧸ N) := Module.IsTorsionFree.of_smul_eq_zero (fun z m hzm => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hN] at hzm
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    rw [Submodule.Quotient.mk_eq_zero, hN]
    refine htor z.natAbs (Int.natAbs_pos.2 hz) x ?_
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq z with h | h
    · rw [← h]; exact hzm
    · rw [show ((z.natAbs : ℤ)) = -z by omega, neg_smul]; exact G.neg_mem hzm)
  let B := Module.finBasis ℤ ((Fin r → ℤ) ⧸ N)
  let φ : (Fin r → ℤ) →+ (Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ N)) → ℤ) :=
    (B.equivFun.toLinearMap.comp N.mkQ).toAddMonoidHom
  have hφ : ∀ a, φ a = B.equivFun (Submodule.Quotient.mk a) := fun a => rfl
  have hφ0 : ∀ a, φ a = 0 ↔ a ∈ G := fun a => by
    rw [hφ, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, hN]
  have hGQ : ∀ a ∈ Q, a ∈ G ↔ a ∈ F := by
    intro a ha
    constructor
    · rintro ⟨f₁, h₁, f₂, h₂, rfl⟩
      exact hface _ ha _ (hFQ h₂) (by simpa using h₁)
    · intro h; exact ⟨a, h, 0, hF0, by simp⟩
  let b : Fin (Module.finrank ℤ ((Fin r → ℤ) ⧸ N)) → Fin r → ℤ := fun j =>
    (Submodule.Quotient.mk_surjective N (B j)).choose
  have hb : ∀ j, Submodule.Quotient.mk (p := N) (b j) = B j := fun j =>
    (Submodule.Quotient.mk_surjective N (B j)).choose_spec
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨m, hm⟩ := B.equivFun.surjective v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N m
    exact ⟨x, hm⟩
  have hbj : ∀ j, φ (b j) = Pi.single j 1 := fun j => by
    rw [hφ, hb]; funext i; rw [Module.Basis.equivFun_self]; simp [Pi.single_apply, eq_comm]
  have hdiff : ∀ a, a - ∑ j, φ a j • b j ∈ G := by
    intro a
    rw [← hφ0, map_sub, map_sum]
    simp only [map_zsmul]
    rw [sub_eq_zero]
    simp only [hbj]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨_, φ, b, hsurj, hbj, fun a ha => (hφ0 a).trans (hGQ a ha),
    fun a => hdiff a, ?_, ?_, hfg.map φ⟩
  · intro x n hn hx
    obtain ⟨q, hq, hqx⟩ := AddSubmonoid.mem_map.1 hx
    obtain ⟨z, rfl⟩ := hsurj x
    have : n • z - q ∈ G := by rw [← hφ0, map_sub, map_nsmul, hqx, sub_self]
    obtain ⟨f₁, h₁, f₂, h₂, he⟩ := this
    have hz : n • (z + f₂) = q + (f₁ + (n - 1) • f₂) := by
      have e2 : n • f₂ = (n - 1) • f₂ + f₂ := by rw [← succ_nsmul, Nat.sub_add_cancel hn]
      rw [smul_add, e2]
      have : n • z = q + f₁ - f₂ := by rw [sub_eq_iff_eq_add] at he; rw [he]; abel
      rw [this]; abel
    have hzQ : z + f₂ ∈ Q := hsat _ n hn (by
      rw [hz]; exact Q.add_mem hq (hFQ (hadd _ h₁ _ (nsmul_mem_of_zero_mem_of_add_mem hF0 hadd h₂ _))))
    refine AddSubmonoid.mem_map.2 ⟨z + f₂, hzQ, ?_⟩
    rw [map_add, (hφ0 f₂).2 ⟨f₂, h₂, 0, hF0, by simp⟩, add_zero]
  · rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, hgen, ← AddMonoidHom.range_eq_map,
      AddMonoidHom.range_eq_top]
    exact hsurj

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates
