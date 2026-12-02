import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7014

def pts (a : Fin 14) (i : Fin 6) : Bool := Nat.testBit (([7, 10, 13, 16, 21, 27, 30, 34, 37, 40, 51, 54, 57, 63] : List Nat).getD a.val 0) i.val

theorem hones : ∀ a : Fin 14, Nat.testBit (((1488531329 : Nat) + (2197422461 : Nat) * 4294967296)) (∑ i : Fin 6, if (pts a) i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem key : ∀ cube : Fin 6 → Fin 3, (∀ x : Fin 6 → Bool, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) → Nat.testBit (((1488531329 : Nat) + (2197422461 : Nat) * 4294967296)) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) →
    ∀ a b : Fin 14, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if (pts a) i then 1 else 0)) → (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if (pts b) i then 1 else 0)) → a = b := by
  decide +kernel

theorem main (cover : Finset (Fin 6 → Fin 3)) (hcard : cover.card ≤ 13)
    (hcov : ∀ x : Fin 6 → Bool, (Nat.testBit (((1488531329 : Nat) + (2197422461 : Nat) * 4294967296)) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔ ∃ cube ∈ cover, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) : False := by
  have himp : ∀ cube ∈ cover, ∀ x : Fin 6 → Bool, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) → Nat.testBit (((1488531329 : Nat) + (2197422461 : Nat) * 4294967296)) (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true :=
    fun cube hc x hx => (hcov x).mpr ⟨cube, hc, hx⟩
  have hex : ∀ a : Fin 14, ∃ cube ∈ cover, (∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if (pts a) i then 1 else 0)) :=
    fun a => (hcov (pts a)).mp (hones a)
  choose g hg hgc using hex
  have hinj : Function.Injective g := by
    intro a b hab
    refine key (g a) (himp _ (hg a)) a b (hgc a) ?_
    rw [hab]; exact hgc b
  have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 14))) (t := cover) g
    (fun a _ => hg a) hinj.injOn
  simp at hle
  omega

end PEqualNP.Outside.L_lib_7014

theorem PEqualNP.Outside.L_lib_7014 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1488531329 : Nat) + (2197422461 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hh
  obtain ⟨cover, hcard, hcov⟩ := hh
  exact PEqualNP.Outside.L_lib_7014.main cover hcard hcov
