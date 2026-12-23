-- Pandoc filter for `make html`: turns the literate pages that Agda writes with
-- `--html-highlight=auto` (Markdown, with the code as highlighted HTML) into
-- pages of the site.
--
--   * Links to modules and literate pages go to their pages here; links to any
--     other file of the repository go to GitHub.
--   * The first code block, which holds the imports, is folded away.

local repo = "https://github.com/cspollard/agda-hep/blob/main/"

-- A path relative to `docs/`, from the root of the repository.
local function fromRoot(path)
  local up, n = path:gsub("^%.%./", "")
  if n == 1 then return up end
  return "docs/" .. path
end

function Link(el)
  local target = el.target
  if target:match("^%a[%w+.-]*:") or target:match("^#") then return nil end
  local path, anchor = target:match("^([^#]*)(#?.*)$")
  local module = path:match("^%.%./src/(.+)%.agda$") or path:match("^%.%./test/(.+)%.agda$")
  local page = path:match("^([^/]+)%.lagda%.md$")
  if module then
    el.target = module:gsub("/", ".") .. ".html" .. anchor
  elseif page then
    el.target = page .. ".html" .. anchor
  else
    el.target = repo .. fromRoot(path) .. anchor
  end
  return el
end

local folded = false

function RawBlock(el)
  if not folded and el.format:match("html") and el.text:match('^<pre class="Agda">') then
    folded = true
    return pandoc.RawBlock("html",
      "<details><summary>Imports</summary>\n" .. el.text .. "\n</details>")
  end
end

-- The page is titled by its first heading.
function Pandoc(doc)
  for _, block in ipairs(doc.blocks) do
    if block.t == "Header" and block.level == 1 then
      doc.meta.pagetitle = pandoc.utils.stringify(block)
      break
    end
  end
  return doc
end
