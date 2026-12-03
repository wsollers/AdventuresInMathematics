import test from "node:test";
import assert from "node:assert/strict";
import {requireSignIn} from "../../server/access.mjs";

test("anonymous pages redirect to ChatGPT sign-in with a local return path", () => {
  const response = requireSignIn(new Request("https://example.test/?topic=sets"));
  assert.equal(response.status,302);
  assert.equal(response.headers.get("location"),"/signin-with-chatgpt?return_to=%2F%3Ftopic%3Dsets");
  assert.equal(response.headers.get("cache-control"),"no-store");
  assert.equal(requireSignIn(new Request("https://example.test//evil.test")).headers.get("location"),"/signin-with-chatgpt?return_to=%2F");
});

test("APIs reject anonymous callers and accept any platform-authenticated account", () => {
  assert.equal(requireSignIn(new Request("https://example.test/api/grade")).status,401);
  for (const id of ["owner", "another-account"]) {
    assert.equal(requireSignIn(new Request("https://example.test/", {headers:{
      "oai-authenticated-user-id":id, "oai-authenticated-user-email":id+"@example.test"
    }})),null);
  }
});
